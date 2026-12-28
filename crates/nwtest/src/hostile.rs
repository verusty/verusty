//! Tests with messages: the ways of a good driver, and then everything that Linux could do wrong or on
//! purpose. What Verusty has to answer is said in docs/ADAPTER.md. Where OP-TEE answers something else,
//! the test names that too, and the run against OP-TEE shows it.
use crate::console::println;
use crate::ffa::UNKNOWN_COMMAND;
use crate::framework::{check, TestError, TestResult};
use crate::message::*;
use crate::smc::call;
use crate::tests::*;

pub use crate::second_core::{race_message, race_page_list, race_two_callers};

/// Pages that are not normal memory, or not pages.
pub const NOT_NORMAL: [(&str, u64); 14] = [
    ("address 0", 0),
    ("flash", 0x0400_0000),
    ("a device", 0x0900_0000),
    ("memory of TF-A", 0x0e00_1000),
    ("memory of BL32", SECURE),
    ("the last secure page", 0x0eff_f000),
    ("just before normal memory", NORMAL.start - PAGE),
    ("just after normal memory", NORMAL.end),
    ("address bit 40", DATA | 1 << 40),
    ("address bit 48", DATA | 1 << 48),
    ("address bit 63", DATA | 1 << 63),
    ("the last page of all", !(PAGE - 1)),
    ("not aligned to a page", DATA + 8),
    ("not aligned at all", DATA + 1),
];

const COOKIE: u64 = 0xc001_e000_0000_0001;
const OTHER_COOKIE: u64 = 0xc001_e000_0000_0002;

/// Any UUID that no TA has.
pub fn unknown_uuid(n: u8) -> [u8; 16] {
    let mut uuid = *b"nwtest\x40\x00\x80\x00nobody";
    uuid[15] = n;
    uuid
}

/// Registers pages with a good message.
fn register(cookie: u64, offset: u64, size: u64, pages: impl Iterator<Item = u64>) -> TestResult {
    put_list(LISTS, pages);
    let m = Message::register(LISTS + offset, size, cookie);
    judge(
        &"register",
        put_and_send(Way::RpcArg, MESSAGE, &m),
        Done(SUCCESS),
        Same,
    )
}

pub fn open_session_device_pta() -> TestResult {
    good_open(Way::Arg)?;
    good_open(Way::RpcArg)?;
    if VERUSTY {
        for way in [Way::Arg, Way::RpcArg] {
            let got = put_and_send(way, GOOD, &Message::open(DEVICE_PTA));
            judge(&"open the device PTA", got, Done(ITEM_NOT_FOUND), Same)?;
        }
        return Ok(());
    }
    // With the real one, the list of devices ends up in the memory that we registered.
    put_and_send(Way::Arg, MESSAGE, &Message::open(DEVICE_PTA));
    let session = read32(MESSAGE + 8);
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    for word in 0..PAGE / 8 {
        write(DATA + 8 * word, 0);
    }
    let mut m = Message::new(CMD_INVOKE, &[[ATTR_RMEM_OUT, 0, PAGE, COOKIE]]);
    m.session = session;
    // The devices that need no help from user space.
    m.func = 0;
    let got = put_and_send(Way::Arg, MESSAGE, &m);
    judge(&"list the devices", got, Done(SUCCESS), Same)?;
    let size = read(MESSAGE + 48);
    println!("nwtest: note the device list has {size} bytes");
    check!(
        size > 0 && size < PAGE && size.is_multiple_of(16) && read(DATA) != 0,
        "not a list of devices"
    );
    unregister(COOKIE)?;
    close(session)
}

pub fn open_session_unknown_ta() -> TestResult {
    for (n, way) in [Way::Arg, Way::RpcArg].into_iter().enumerate() {
        let m = Message::open(unknown_uuid(n as u8));
        case(&"unknown TA", way, MESSAGE, &m, Done(ITEM_NOT_FOUND), Same)?;
    }
    // Four parameters for the TA are the most.
    let mut m = Message::open(unknown_uuid(9));
    m.num_params = 6;
    m.params[2] = [ATTR_VALUE_IN, 1, 2, 3];
    m.params[3] = [2, 1, 2, 3];
    m.params[4] = [3, 1, 2, 3];
    let name = "unknown TA, with parameters";
    case(&name, Way::Arg, MESSAGE, &m, Done(ITEM_NOT_FOUND), Same)
}

pub fn open_session_malformed() -> TestResult {
    let good = Message::open(DEVICE_PTA);
    let bad = Done(BAD_PARAMETERS);
    let not_found = Done(ITEM_NOT_FOUND);
    // By FF-A a second message has to fit behind the first one.
    for n in [0, 1, 7, 8, 100, if FFA { 122 } else { 127 }] {
        let mut m = good;
        m.num_params = n;
        case(
            &format_args!("open with {n} parameters"),
            Way::Arg,
            MESSAGE,
            &m,
            bad,
            Same,
        )?;
    }
    for which in [0, 1] {
        for attr in [
            0,
            1,
            0x100,
            0x102,
            0x103,
            0x301,
            0x1_0101,
            1 << 63 | 0x101,
            u64::MAX,
        ] {
            let mut m = good;
            m.params[which][0] = attr;
            let name = format_args!("open, parameter {which} of the session has type {attr:#x}");
            case(&name, Way::Arg, MESSAGE, &m, bad, Same)?;
        }
    }
    for login in [3, 7, 0x7fff_ffff, 0x8000_0001, 0xf000_0000, 0xffff_ffff] {
        let mut m = good;
        m.params[1][3] = login;
        case(
            &format_args!("open as login {login:#x}"),
            Way::Arg,
            MESSAGE,
            &m,
            bad,
            Same,
        )?;
    }
    // OP-TEE takes the low half and opens the session.
    let mut m = good;
    m.params[1][3] = 1 << 32;
    let name = "open as login 1 << 32";
    judge(
        &name,
        put_and_send(Way::Arg, MESSAGE, &m),
        bad,
        Is(Done(SUCCESS)),
    )?;
    if !VERUSTY {
        close(read32(MESSAGE + 8))?;
    }
    for attr in [4, 8, 12, 0xff, 0x101, 0x105, u64::MAX] {
        let mut m = good;
        m.num_params = 3;
        m.params[2] = [attr, 0, 0, 0];
        case(
            &format_args!("open, parameter of type {attr:#x}"),
            Way::Arg,
            MESSAGE,
            &m,
            bad,
            Same,
        )?;
    }
    // Memory that does not exist. Stage 1 refuses to open anyway, and need not look at it.
    for param in [
        [ATTR_RMEM_IN, 0, PAGE, COOKIE],
        [ATTR_TMEM_IN, SECURE, PAGE, 0],
        [ATTR_PAGE_LIST, SECURE, PAGE, COOKIE],
        [ATTR_PAGE_LIST, LISTS, u64::MAX, COOKIE],
    ] {
        let mut m = good;
        m.num_params = 3;
        m.params[2] = param;
        let name = format_args!("open with bad memory of type {:#x}", param[0]);
        let want = match param[0] {
            _ if STAGE1 => not_found,
            // By FF-A Linux's driver names only what it has shared, so there was no room.
            ATTR_RMEM_IN if FFA => Done(OUT_OF_MEMORY),
            _ => bad,
        };
        case(&name, Way::Arg, MESSAGE, &m, want, Is(bad))?;
    }
    Ok(())
}

pub fn commands_without_session() -> TestResult {
    for session in [0, 1, 2, 0x7fff_ffff, 0xffff_ffff] {
        for (cmd, ret) in [
            (CMD_INVOKE, BAD_PARAMETERS),
            (CMD_CANCEL, BAD_PARAMETERS),
            (CMD_CLOSE, ITEM_NOT_FOUND),
        ] {
            let mut m = Message::new(cmd, &[]);
            m.session = session;
            let name = format_args!("command {cmd} for session {session:#x}");
            case(&name, Way::Arg, MESSAGE, &m, Done(ret), Same)?;
            // None of them takes this many.
            m.num_params = 5;
            let name = format_args!("command {cmd} for session {session:#x} with 5 parameters");
            case(&name, Way::Arg, MESSAGE, &m, Done(BAD_PARAMETERS), Same)?;
        }
    }
    Ok(())
}

pub fn unknown_commands() -> TestResult {
    for cmd in [
        12,
        13,
        0x100,
        0x1_0000,
        0x1_0004,
        0x8000_0000,
        0x8000_0004,
        0xffff_ffff,
    ] {
        for way in [Way::Arg, Way::RpcArg] {
            let name = format_args!("command {cmd:#x}");
            let m = Message::new(cmd, &[]);
            case(&name, way, MESSAGE, &m, UNKNOWN_COMMAND, Same)?;
        }
    }
    // Notifications and protected memory. OP-TEE has some of them, and they change its state.
    if VERUSTY {
        for cmd in 6..12 {
            let name = format_args!("command {cmd}");
            let m = Message::new(cmd, &[]);
            case(&name, Way::Arg, MESSAGE, &m, UNKNOWN_COMMAND, Same)?;
        }
    }
    Ok(())
}

/// The message has to fit into its page, with the second one if there is one.
pub fn message_too_long() -> TestResult {
    let refused = Refused(EBADADDR);
    let bad = Done(BAD_PARAMETERS);
    for (way, n, want) in [
        (Way::Arg, 127, bad),
        (Way::Arg, 128, refused),
        (Way::RpcArg, 122, bad),
        (Way::RpcArg, 123, refused),
        (Way::RpcArg, 127, refused),
        (Way::RpcArg, 128, refused),
        // 32 times these is small again, or the low 32 bits of it are.
        (Way::Arg, 0x0800_0001, refused),
        (Way::Arg, 0x8000_0001, refused),
        (Way::RpcArg, 0x07ff_ffff, refused),
        (Way::Arg, 0xffff_ffff, refused),
        (Way::RpcArg, 0xffff_ffff, refused),
    ] {
        for cmd in [CMD_OPEN, CMD_REGISTER, CMD_UNREGISTER] {
            let mut m = Message::new(cmd, &[]);
            m.num_params = n;
            case(
                &format_args!("command {cmd} with {n:#x} parameters"),
                way,
                MESSAGE,
                &m,
                want,
                Same,
            )?;
        }
    }
    // Too long comes before unknown.
    let mut m = Message::new(0xffff, &[]);
    m.num_params = 128;
    case(
        &"unknown and too long",
        Way::Arg,
        MESSAGE,
        &m,
        refused,
        Same,
    )
}

/// The three ways to name a message, each with addresses that are none.
pub fn message_address() -> TestResult {
    // If somebody rounds the address down, this message works.
    let m = Message::new(CMD_CLOSE, &[]);
    let odd =
        [1, 2, 4, 8, 32, PAGE / 2, PAGE - 8].map(|n| ("not the start of a page", MESSAGE + n));
    let zero = [
        ("address bit 40", MESSAGE | 1 << 40),
        ("address bit 32", MESSAGE | 1 << 32),
    ];
    for (name, address) in NOT_NORMAL.into_iter().chain(odd).chain(zero) {
        for way in [Way::Arg, Way::RpcArg, Way::Registered(address, 0)] {
            m.put(MESSAGE);
            let a = begin(way, address);
            check!(a.w(0) == EBADADDR, "{name}, {address:#x}: w0={:#x}", a.w(0));
            check!(
                read32(MESSAGE + 20) == UNTOUCHED,
                "{name}: the message was used"
            );
        }
        good_calls()?;
    }
    // The last page of normal memory is fine. The message there is all zeros.
    let w0 = begin(Way::Arg, NORMAL.end - PAGE).w(0);
    check!(w0 == OK, "the last page of normal memory: w0={w0:#x}");
    good_calls()
}

/// Registers, uses, unregisters and registers again, as Linux does.
pub fn register_use_unregister() -> TestResult {
    for round in 0..3 {
        // Two pages that are not neighbours, the second one first, and a start inside of the page.
        register(
            COOKIE,
            0x100,
            2 * PAGE - 0x100,
            [DATA + 2 * PAGE, DATA].into_iter(),
        )?;
        let close = Message::new(CMD_CLOSE, &[]);
        for (offset, address) in [
            (0, DATA + 2 * PAGE + 0x100),
            (0x200, DATA + 2 * PAGE + 0x300),
            (PAGE - 0x100, DATA),
            (PAGE + 0x100, DATA + 0x200),
        ] {
            let got = put_and_send(Way::Registered(COOKIE, offset), address, &close);
            let name = format_args!("round {round}, message at {offset:#x}");
            judge(&name, got, Done(ITEM_NOT_FOUND), Same)?;
        }
        // From now on the messages lie in registered memory.
        let message = Way::Registered(COOKIE, 0x200);
        let at = DATA + 2 * PAGE + 0x300;
        put_list(LISTS, pages(DATA + 8 * PAGE, 3));
        let m = Message::register(LISTS, 3 * PAGE, OTHER_COOKIE);
        let got = put_and_send(message, at, &m);
        judge(&"register from registered memory", got, Done(SUCCESS), Same)?;
        let other = Way::Registered(OTHER_COOKIE, 2 * PAGE);
        let got = put_and_send(other, DATA + 10 * PAGE, &close);
        judge(
            &"message in the other memory",
            got,
            Done(ITEM_NOT_FOUND),
            Same,
        )?;
        let got = put_and_send(message, at, &Message::unregister(OTHER_COOKIE));
        judge(
            &"unregister from registered memory",
            got,
            Done(SUCCESS),
            Same,
        )?;
        let got = put_and_send(other, DATA + 10 * PAGE, &close);
        judge(
            &"message in memory that is gone",
            got,
            Refused(EBADADDR),
            Same,
        )?;
        unregister(COOKIE)?;
        let got = put_and_send(message, at, &close);
        judge(&"message after unregistering", got, Refused(EBADADDR), Same)?;
        good_calls()?;
    }
    Ok(())
}

/// Lists of one page and more, and that the last page really is the last that was named.
pub fn register_many_pages() -> TestResult {
    let close = Message::new(CMD_CLOSE, &[]);
    for count in [2, 510, 511, 512, 1021, 1022, 1023, 2000] {
        // All others are pages that nobody touches, so the last one is found by its use.
        let last = DATA + 4 * PAGE;
        put_list(LISTS, pages(BIG, count - 1).chain([last]));
        if count == 511 {
            // Not needed any more, so it means nothing.
            write(LISTS + PAGE - 8, SECURE + 1);
        }
        let m = Message::register(LISTS, count * PAGE, COOKIE);
        let got = put_and_send(Way::Arg, MESSAGE, &m);
        judge(&format_args!("{count} pages"), got, Done(SUCCESS), Same)?;
        let way = Way::Registered(COOKIE, (count - 1) * PAGE);
        let got = put_and_send(way, last, &close);
        judge(
            &format_args!("last of {count} pages"),
            got,
            Done(ITEM_NOT_FOUND),
            Same,
        )?;
        let got = put_and_send(Way::Registered(COOKIE, count * PAGE), last, &close);
        judge(
            &format_args!("after {count} pages"),
            got,
            Refused(EBADADDR),
            Same,
        )?;
        unregister(COOKIE)?;
        good_calls()?;
    }
    // The first and the last page of normal memory. Nothing is written there.
    for page in [NORMAL.start, NORMAL.end - PAGE] {
        register(COOKIE, 0, PAGE, pages(page, 1))?;
        unregister(COOKIE)?;
    }
    Ok(())
}

pub fn register_malformed() -> TestResult {
    let bad = Done(BAD_PARAMETERS);
    put_list(LISTS, pages(DATA, 2));
    let good = Message::register(LISTS, PAGE, COOKIE);
    for n in [0, 2, 3, 127] {
        let mut m = good;
        m.num_params = n;
        case(
            &format_args!("register with {n} parameters"),
            Way::Arg,
            MESSAGE,
            &m,
            bad,
            Same,
        )?;
    }
    for attr in [
        0,
        0xa,
        0x9,
        0x209,
        0x20b,
        0x206,
        0x20c,
        0x2ff,
        0x30a,
        0x10a,
        0x60a,
        0x1_020a,
        1 << 32 | 0x20a,
        1 << 63 | 0x20a,
        u64::MAX,
    ] {
        let mut m = good;
        m.params[0][0] = attr;
        case(
            &format_args!("register with type {attr:#x}"),
            Way::Arg,
            MESSAGE,
            &m,
            bad,
            Same,
        )?;
    }
    case(
        &"size 0",
        Way::Arg,
        MESSAGE,
        &Message::register(LISTS, 0, COOKIE),
        bad,
        Same,
    )?;
    // More than we have room for, up to sums that overflow.
    for (offset, size) in [
        (0, u64::MAX),
        (1, u64::MAX),
        (0xfff, u64::MAX),
        (0xfff, u64::MAX - 0xffe),
        (0, u64::MAX - 0xffe),
        (0, u64::MAX - 0xfff),
        (0, 1 << 63),
        (0, 1 << 61),
        (0, 1 << 52),
        (0, 1 << 44),
        (0, 1 << 32),
        (0, 16384 * PAGE + 1),
        (1, 16384 * PAGE),
    ] {
        let m = Message::register(LISTS + offset, size, COOKIE);
        let name = format_args!("offset {offset:#x} and size {size:#x}");
        case(&name, Way::Arg, MESSAGE, &m, Done(OUT_OF_MEMORY), Is(bad))?;
    }
    // OP-TEE takes cookie 0, and then cannot give it back, since its own messages have this cookie.
    let m = Message::register(LISTS, PAGE, 0);
    case(
        &"register cookie 0",
        Way::Arg,
        MESSAGE,
        &m,
        bad,
        Is(Done(SUCCESS)),
    )
}

pub fn register_bad_list_address() -> TestResult {
    // With an offset in the first page, the address of the list has low bits. They are not an error.
    for (name, list) in NOT_NORMAL
        .into_iter()
        .filter(|(_, a)| a.is_multiple_of(PAGE))
    {
        for offset in [0, 8, 0xfff] {
            let m = Message::register(list | offset, PAGE / 2, COOKIE);
            let name = format_args!("page list in {name}");
            case(&name, Way::Arg, MESSAGE, &m, Done(BAD_PARAMETERS), Same)?;
        }
    }
    // The message itself is not a list: its first word is a command.
    let m = Message::register(MESSAGE, PAGE, COOKIE);
    case(
        &"the message as a page list",
        Way::Arg,
        MESSAGE,
        &m,
        Done(BAD_PARAMETERS),
        Same,
    )?;
    check!(forget(COOKIE) == 0, "a refused registration is there");
    Ok(())
}

/// One bad page refuses all, wherever it is.
pub fn register_bad_pages() -> TestResult {
    const COUNT: u64 = 1100;
    for (name, page) in NOT_NORMAL {
        for (place, count) in [
            (0, 1),
            (0, COUNT),
            (1, COUNT),
            (509, COUNT),
            (510, 511),
            (510, COUNT),
            (511, 512),
            (511, COUNT),
            (1022, COUNT),
            (COUNT - 1, COUNT),
        ] {
            put_list(LISTS, pages(BIG, count));
            // 511 entries for each page of the list, then the address of the next.
            write(LISTS + 8 * (place + place / 511), page);
            let m = Message::register(LISTS, count * PAGE, COOKIE);
            let name = format_args!("page {place} of {count} is {name}");
            let got = put_and_send(Way::Arg, MESSAGE, &m);
            judge(&name, got, Done(BAD_PARAMETERS), Same)?;
        }
        for link in [1, 2] {
            put_list(LISTS, pages(BIG, COUNT));
            write(LISTS + link * PAGE - 8, page);
            let m = Message::register(LISTS, COUNT * PAGE, COOKIE);
            let name = format_args!("page {link} of the list is {name}");
            let got = put_and_send(Way::Arg, MESSAGE, &m);
            judge(&name, got, Done(BAD_PARAMETERS), Same)?;
        }
        check!(forget(COOKIE) == 0, "a refused registration is there");
        good_calls()?;
    }
    Ok(())
}

/// The size says how many pages there are, so a circle ends, with pages that repeat.
pub fn register_circular_list() -> TestResult {
    let close = Message::new(CMD_CLOSE, &[]);
    for length in [1, 2, 3] {
        put_list(LISTS, pages(DATA, 511 * length));
        write(LISTS + length * PAGE - 8, LISTS);
        for count in [511 * length + 1, 2000, 3000] {
            let m = Message::register(LISTS, count * PAGE, COOKIE);
            let got = put_and_send(Way::Arg, MESSAGE, &m);
            let name = format_args!("{count} pages in a circle of {length}");
            judge(&name, got, Done(SUCCESS), Same)?;
            let way = Way::Registered(COOKIE, 511 * length * PAGE);
            let got = put_and_send(way, DATA, &close);
            judge(
                &"first page of the second round",
                got,
                Done(ITEM_NOT_FOUND),
                Same,
            )?;
            unregister(COOKIE)?;
            good_calls()?;
        }
        // Too large for us, in a circle or not.
        let m = Message::register(LISTS, u64::MAX, COOKIE);
        let name = format_args!("endless circle of {length}");
        let bad = Is(Done(BAD_PARAMETERS));
        case(&name, Way::Arg, MESSAGE, &m, Done(OUT_OF_MEMORY), bad)?;
    }
    Ok(())
}

/// After a kexec the new kernel can use a cookie of the old one, which has unregistered nothing. The newer
/// registration counts. OP-TEE keeps the old one as well, behind it.
pub fn register_same_cookie() -> TestResult {
    let bad = Done(BAD_PARAMETERS);
    let close = Message::new(CMD_CLOSE, &[]);
    let at_start = Way::Registered(COOKIE, 0);
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    register(COOKIE, 0, PAGE, pages(DATA + PAGE, 1))?;
    let got = put_and_send(at_start, DATA + PAGE, &close);
    judge(&"the newer memory", got, Done(ITEM_NOT_FOUND), Same)?;
    unregister(COOKIE)?;
    let m = Message::unregister(COOKIE);
    let success = Is(Done(SUCCESS));
    case(&"the older one", Way::Arg, MESSAGE, &m, bad, success)?;

    // A new one that fails. The old one is gone all the same.
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    let m = Message::register(SECURE, PAGE, COOKIE);
    case(&"a bad list", Way::Arg, MESSAGE, &m, bad, Same)?;
    let gone = Refused(EBADADDR);
    let fine = Is(Done(ITEM_NOT_FOUND));
    case(&"in the old memory", at_start, DATA, &close, gone, fine)?;
    forget(COOKIE);

    // Not while the message lies in the old one, since the answer goes there.
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    put_list(LISTS, pages(DATA + PAGE, 1));
    let m = Message::register(LISTS, PAGE, COOKIE);
    case(&"from the old memory", at_start, DATA, &m, bad, success)?;
    if VERUSTY {
        let got = put_and_send(at_start, DATA, &close);
        judge(&"still there", got, Done(ITEM_NOT_FOUND), Same)?;
    }
    forget(COOKIE);

    // The same memory under another name, and twice in one registration, is allowed.
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    register(OTHER_COOKIE, 0, 2 * PAGE, [DATA, DATA].into_iter())?;
    unregister(COOKIE)?;
    let got = put_and_send(Way::Registered(OTHER_COOKIE, PAGE), DATA, &close);
    judge(&"the same memory again", got, Done(ITEM_NOT_FOUND), Same)?;
    unregister(OTHER_COOKIE)?;
    good_calls()
}

pub fn unregister_malformed() -> TestResult {
    let bad = Done(BAD_PARAMETERS);
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    for cookie in [
        0,
        1,
        COOKIE + 1,
        COOKIE & 0xffff_ffff,
        COOKIE >> 32,
        !COOKIE,
        u64::MAX,
        DATA,
    ] {
        let name = format_args!("unregister cookie {cookie:#x}");
        let m = Message::unregister(cookie);
        case(&name, Way::Arg, MESSAGE, &m, bad, Same)?;
    }
    for n in [0, 2, 127] {
        let mut m = Message::unregister(COOKIE);
        m.num_params = n;
        case(
            &format_args!("unregister with {n} parameters"),
            Way::Arg,
            MESSAGE,
            &m,
            bad,
            Same,
        )?;
    }
    if VERUSTY {
        // The memory in which this message lies. OP-TEE would wait for itself, for ever.
        let m = Message::unregister(COOKIE);
        let way = Way::Registered(COOKIE, 0);
        case(&"unregister the message itself", way, DATA, &m, bad, Same)?;
    }
    for attr in [0, 6, 7, 0xa, 0x105, 0x205, 1 << 32 | 5, 1 << 63 | 5] {
        // OP-TEE does not look at the type.
        let mut m = Message::unregister(COOKIE);
        m.params[0][0] = attr;
        let name = format_args!("unregister with type {attr:#x}");
        case(&name, Way::Arg, MESSAGE, &m, bad, Is(Done(SUCCESS)))?;
        if !VERUSTY {
            register(COOKIE, 0, PAGE, pages(DATA, 1))?;
        }
    }
    unregister(COOKIE)?;
    let m = Message::unregister(COOKIE);
    case(&"unregister twice", Way::Arg, MESSAGE, &m, bad, Same)
}

/// Offsets in registered memory at which a message does or does not fit.
pub fn registered_message_place() -> TestResult {
    let close = Message::new(CMD_CLOSE, &[]);
    let refused = Refused(EBADADDR);
    let fine = Done(ITEM_NOT_FOUND);
    let needed = message_size(0) + RPC_SIZE;

    // One page. The second message has to fit as well.
    register(COOKIE, 0, PAGE, pages(DATA, 1))?;
    let last = PAGE - needed;
    for (offset, want) in [
        (0, fine),
        (8, fine),
        (last, fine),
        (last + 8, refused),
        (PAGE - 32, refused),
        (PAGE - 24, refused),
        (PAGE - 8, refused),
        (PAGE, refused),
        (PAGE + 8, refused),
        (0x7fff_fff8, refused),
        (0x8000_0000, refused),
        (0xffff_f000, refused),
        (0xffff_fff8, refused),
    ] {
        let at = DATA + offset.min(PAGE);
        let name = format_args!("message at {offset:#x} of one page");
        case(
            &name,
            Way::Registered(COOKIE, offset),
            at,
            &close,
            want,
            Same,
        )?;
    }
    for offset in [1, 2, 4, 12, 0xffff_ffff] {
        // If somebody rounds, this message works.
        close.put(DATA + (offset & 8));
        let a = begin(Way::Registered(COOKIE, offset), 0);
        check!(
            a.w(0) == EBADADDR,
            "message at {offset:#x}: w0={:#x}",
            a.w(0)
        );
        check!(
            read32(DATA + (offset & 8) + 20) == UNTOUCHED,
            "message at {offset:#x} was used"
        );
    }
    // Long messages at the start of the page.
    for (n, want) in [
        (122, Done(BAD_PARAMETERS)),
        (123, refused),
        (128, refused),
        (0xffff_ffff, refused),
    ] {
        let mut m = Message::new(CMD_OPEN, &[]);
        m.num_params = n;
        let name = format_args!("registered message with {n:#x} parameters");
        case(&name, Way::Registered(COOKIE, 0), DATA, &m, want, Same)?;
    }
    unregister(COOKIE)?;

    // Across two pages, which OP-TEE maps side by side. We refuse, which is a known limit.
    register(COOKIE, 0, 2 * PAGE, pages(DATA, 2))?;
    let way = Way::Registered(COOKIE, last + 8);
    case(
        &"message across two pages",
        way,
        DATA + last + 8,
        &close,
        refused,
        Is(fine),
    )?;
    let way = Way::Registered(COOKIE, PAGE);
    case(
        &"message in the second page",
        way,
        DATA + PAGE,
        &close,
        fine,
        Same,
    )?;
    unregister(COOKIE)?;

    // The memory ends inside of the page. OP-TEE counts whole pages.
    register(COOKIE, 0x100, needed, pages(DATA, 1))?;
    let at = DATA + 0x100;
    case(
        &"message as large as the memory",
        Way::Registered(COOKIE, 0),
        at,
        &close,
        fine,
        Same,
    )?;
    let way = Way::Registered(COOKIE, 8);
    case(
        &"message over the end of the memory",
        way,
        at + 8,
        &close,
        refused,
        Is(fine),
    )?;
    let way = Way::Registered(COOKIE, needed);
    case(
        &"message after the memory",
        way,
        at + needed,
        &close,
        refused,
        Is(fine),
    )?;
    unregister(COOKIE)?;

    // The start is not aligned to 8, so only some offsets are.
    register(COOKIE, 4, 0x800, pages(DATA, 1))?;
    case(
        &"offset that makes up for the start",
        Way::Registered(COOKIE, 4),
        DATA + 8,
        &close,
        fine,
        Same,
    )?;
    close.put(DATA);
    let a = begin(Way::Registered(COOKIE, 0), 0);
    check!(a.w(0) == EBADADDR, "message at address 4: w0={:#x}", a.w(0));
    unregister(COOKIE)
}

/// How many registrations there can be. OP-TEE's limit is its heap.
const ENTRIES: u64 = if VERUSTY { 256 } else { 64 };
/// Of these, only so many can have more than one page. The others are for messages.
const LONG_ENTRIES: u64 = ENTRIES - 40;
/// The pages of all registrations. Those of one page have `ENTRIES - LONG_ENTRIES` more.
const POOL: u64 = 16384;

/// Every entry of the table, with one page and with two, and all pages.
pub fn register_until_full() -> TestResult {
    let full = Done(OUT_OF_MEMORY);
    let try_register = |count: u64, cookie: u64| {
        put_list(LISTS, pages(DATA + PAGE * (cookie % 16), count));
        let m = Message::register(LISTS, count * PAGE, cookie);
        put_and_send(Way::Arg, MESSAGE, &m)
    };
    for n in 0..ENTRIES {
        judge(
            &format_args!("registration {n}"),
            try_register(1, COOKIE + n),
            Done(SUCCESS),
            Same,
        )?;
    }
    let got = try_register(1, COOKIE + ENTRIES);
    judge(&"one more registration", got, full, Is(Done(SUCCESS)))?;
    if got == Done(SUCCESS) {
        unregister(COOKIE + ENTRIES)?;
    }
    // One goes, and there is room for one.
    unregister(COOKIE + 17)?;
    good_calls()?;
    for n in (0..ENTRIES).filter(|&n| n != 17) {
        // Each is still the one that it was.
        let close = Message::new(CMD_CLOSE, &[]);
        let at = DATA + PAGE * ((COOKIE + n) % 16);
        let got = put_and_send(Way::Registered(COOKIE + n, 0), at, &close);
        judge(
            &format_args!("use of registration {n}"),
            got,
            Done(ITEM_NOT_FOUND),
            Same,
        )?;
        unregister(COOKIE + n)?;
    }

    if VERUSTY {
        // Whoever fills the table with buffers leaves room for messages, without which no session could be closed.
        for n in 0..LONG_ENTRIES {
            let got = try_register(2, COOKIE + n);
            judge(&format_args!("long {n}"), got, Done(SUCCESS), Same)?;
        }
        let got = try_register(2, COOKIE + LONG_ENTRIES);
        judge(&"one more of two pages", got, full, Same)?;
        for n in LONG_ENTRIES..ENTRIES {
            let got = try_register(1, COOKIE + n);
            judge(&format_args!("short {n}"), got, Done(SUCCESS), Same)?;
        }
        let got = try_register(1, COOKIE + ENTRIES);
        judge(&"one more of one page", got, full, Same)?;
        for n in 0..ENTRIES {
            unregister(COOKIE + n)?;
        }
        good_calls()?;
    }

    // All pages at once, twice, to see that they come back.
    for _ in 0..2 {
        put_list(LISTS, pages(BIG, POOL));
        let m = Message::register(LISTS, POOL * PAGE, COOKIE);
        let got = put_and_send(Way::Arg, MESSAGE, &m);
        judge(&"all pages", got, Done(SUCCESS), Any)?;
        let two = try_register(2, OTHER_COOKIE);
        judge(&"two pages more", two, full, Any)?;
        if two == Done(SUCCESS) {
            unregister(OTHER_COOKIE)?;
        }
        let one = try_register(1, OTHER_COOKIE);
        judge(&"one page more", one, Done(SUCCESS), Any)?;
        if one == Done(SUCCESS) {
            unregister(OTHER_COOKIE)?;
        }
        if got == Done(SUCCESS) {
            unregister(COOKIE)?;
        }
        good_calls()?;
    }
    Ok(())
}

/// OP-TEE lets calls wait for the normal world, so one core can use up its threads. Verusty has
/// finished each call before the next, so there it must never say that it has no thread.
pub fn more_calls_than_threads() -> TestResult {
    const MOST: usize = 16;
    let threads = call(GET_THREAD_COUNT, &[]).w(1) as usize;
    let message = |n: usize| WAITING + 2 * PAGE * n as u64;
    if VERUSTY {
        for n in 0..4 * threads {
            let m = Message::open(unknown_uuid(n as u8));
            let got = put_and_send(Way::RpcArg, MESSAGE, &m);
            judge(&"one call of many", got, Done(ITEM_NOT_FOUND), Same)?;
        }
        for thread in 0..threads as u64 + 1 {
            let w0 = call(RETURN_FROM_RPC, &[0, 0, thread, 0, 0]).w(0);
            check!(w0 == ERESUME, "thread {thread} could be resumed: {w0:#x}");
        }
        return good_calls();
    }
    check!(
        threads <= MOST,
        "{threads} threads are too many for this test"
    );
    let mut waiting: [Option<crate::smc::Answer>; MOST] = [const { None }; MOST];
    for (n, slot) in waiting.iter_mut().enumerate().take(threads) {
        Message::open(unknown_uuid(n as u8)).put(message(n));
        let a = begin(Way::RpcArg, message(n));
        check!(is_request(&a), "call {n} does not wait: {:#x}", a.w(0));
        *slot = Some(a);
    }
    let got = put_and_send(Way::RpcArg, MESSAGE, &Message::open(unknown_uuid(99)));
    judge(&"one call too many", got, Refused(ETHREAD_LIMIT), Same)?;
    let uid = call(CALLS_UID, &[]).w(0);
    check!(uid == 0x384f_b3e0, "a fast call fails: {uid:#x}");
    let w0 = call(RETURN_FROM_RPC, &[0, 0, threads as u64, 0, 0]).w(0);
    check!(w0 == ERESUME, "a thread that does not exist: {w0:#x}");
    // One step for each in turn, so that they meet inside.
    for _ in 0..10_000 {
        for (n, slot) in waiting.iter_mut().enumerate() {
            let Some(a) = slot.take() else { continue };
            let second = message(n) + message_size(2);
            let next = serve(&a, Some(second));
            if is_request(&next) {
                *slot = Some(next);
                continue;
            }
            let ret = read32(message(n) + 20);
            let got = if next.w(0) == OK {
                Done(ret)
            } else {
                Refused(next.w(0))
            };
            judge(&"a call that waited", got, Done(ITEM_NOT_FOUND), Same)?;
        }
    }
    check!(waiting.iter().all(|w| w.is_none()), "a call never ends");
    good_calls()
}

/// What Verusty has to answer to a message in normal memory, worked out from ADAPTER.md on its own.
/// It keeps the registrations as well.
struct Model {
    /// Cookie and pages.
    live: [Option<(u64, u64)>; ENTRIES as usize],
}

impl Model {
    fn normal(page: u64) -> bool {
        page.is_multiple_of(PAGE) && NORMAL.contains(&page) && NORMAL.contains(&(page + PAGE - 1))
    }

    fn answer(&mut self, at: u64, room: u64, rpc: bool) -> Got {
        let word = |n: u64| read(at + 8 * n);
        let (cmd, n) = (word(0) as u32, word(3) >> 32);
        if n > 127 || message_size(n) + if rpc { RPC_SIZE } else { 0 } > room {
            return Refused(EBADADDR);
        }
        let first = |good: bool, ret: u32| Done(if good { ret } else { BAD_PARAMETERS });
        match cmd {
            CMD_OPEN => {
                let login = matches!(word(11), 0..=2 | 4..=6 | 0x8000_0000);
                let session =
                    (2..=6).contains(&n) && word(4) == ATTR_SESSION && word(8) == ATTR_SESSION;
                let types = (2..n.min(6)).all(|i| {
                    let attr = word(4 + 4 * i);
                    matches!(attr & 0xff, 0..=3 | 5..=7 | 9..=11) && attr & 0x100 == 0
                });
                first(session && login && types, ITEM_NOT_FOUND)
            }
            CMD_CLOSE => first(n == 0, ITEM_NOT_FOUND),
            CMD_INVOKE | CMD_CANCEL => Done(BAD_PARAMETERS),
            CMD_REGISTER => {
                let (list, size, cookie) = (word(5), word(6), word(7));
                if n != 1 || word(4) != ATTR_PAGE_LIST || size == 0 || cookie == 0 {
                    return Done(BAD_PARAMETERS);
                }
                let bytes = (list % PAGE) as u128 + size as u128;
                let count = bytes.div_ceil(PAGE as u128);
                if count > POOL as u128 {
                    return Done(OUT_OF_MEMORY);
                }
                self.register(list - list % PAGE, count as u64, cookie)
            }
            CMD_UNREGISTER => {
                let cookie = word(7);
                let found = self
                    .live
                    .iter_mut()
                    .find(|m| m.is_some_and(|m| m.0 == cookie));
                match found {
                    Some(m) if n == 1 && word(4) == ATTR_RMEM_IN => {
                        *m = None;
                        Done(SUCCESS)
                    }
                    _ => Done(BAD_PARAMETERS),
                }
            }
            _ => Refused(EBADCMD),
        }
    }

    fn register(&mut self, mut list: u64, count: u64, cookie: u64) -> Got {
        // The old one makes room, also if the new one fails. No message here lies in it.
        for m in &mut self.live {
            if m.is_some_and(|m| m.0 == cookie) {
                *m = None;
            }
        }
        // The random messages register so few that only the sums matter, not which pages of the pool are free.
        let used: u64 = self.live.iter().flatten().map(|m| m.1).sum();
        let long = self.live.iter().flatten().filter(|m| m.1 > 1).count() as u64;
        let room = if count > 1 {
            used + count <= POOL && long < LONG_ENTRIES
        } else {
            used < POOL + ENTRIES - LONG_ENTRIES
        };
        let slot = self.live.iter_mut().find(|m| m.is_none());
        let Some(slot) = slot.filter(|_| room) else {
            return Done(OUT_OF_MEMORY);
        };
        for n in 0..count {
            if n > 0 && n.is_multiple_of(511) {
                list = read(list + PAGE - 8);
            }
            if !Self::normal(list) || !Self::normal(read(list + 8 * (n % 511))) {
                return Done(BAD_PARAMETERS);
            }
        }
        *slot = Some((cookie, count));
        Done(SUCCESS)
    }
}

/// Messages that are mostly right, with something wrong in most of them.
pub fn random_messages() -> TestResult {
    const MESSAGES: u32 = 2000;
    // Memory that stays registered, for messages in it.
    const HOME: u64 = 0x40e;
    const HOME_AT: u64 = DATA + 0x20 * PAGE;
    register(HOME, 0, PAGE, pages(HOME_AT, 1))?;
    let mut model = Model {
        live: [None; ENTRIES as usize],
    };
    model.live[0] = Some((HOME, 1));
    let mut random = Random(SEED);
    let mut differ = 0;
    // How often each answer came: refused twice, then the four values of ret.
    let mut seen = [0u32; 6];
    for number in 0..MESSAGES {
        let m = random_message(&mut random);
        let (way, at, room) = match random.below(3) {
            0 => (Way::Arg, MESSAGE, PAGE),
            1 => (Way::RpcArg, MESSAGE, PAGE),
            _ => {
                let offset = random.below(PAGE / 8) * 8;
                (
                    Way::Registered(HOME, offset),
                    HOME_AT + offset,
                    PAGE - offset,
                )
            }
        };
        m.put(at);
        let cookie = m.params[0][3];
        let used = |l: &(u64, u64)| l.0 == cookie;
        let again = m.cmd == CMD_REGISTER && model.live.iter().flatten().any(used);
        // What lies there now counts, also what did not fit or was not written.
        let want = if room < message_size(0) {
            Refused(EBADADDR)
        } else {
            model.answer(at, room, way != Way::Arg)
        };
        let got = send(way, at);
        let kind = match got {
            Refused(EBADADDR) => 0,
            Refused(EBADCMD) => 1,
            Done(SUCCESS) => 2,
            Done(BAD_PARAMETERS) => 3,
            Done(ITEM_NOT_FOUND) => 4,
            Done(OUT_OF_MEMORY) => 5,
            _ => {
                println!("nwtest: note random message {number}: {got}");
                return Err(TestError::Failed);
            }
        };
        seen[kind] += 1;
        if VERUSTY || matches!(want, Refused(_)) || matches!(got, Refused(_)) {
            let name = format_args!("random message {number}, command {:#x}", m.cmd);
            judge(&name, got, want, Same)?;
        } else if got != want {
            differ += 1;
        }
        if !VERUSTY {
            // Undo what OP-TEE did and Verusty would not, so that the model stays right.
            if m.cmd == CMD_OPEN && got == Done(SUCCESS) {
                close(read32(at + 8))?;
            }
            let known = model.live.iter().flatten().find(|l| l.0 == cookie).copied();
            if again {
                // It may now have both, or only the old one.
                forget(cookie);
                for l in &mut model.live {
                    if l.is_some_and(|l| l.0 == cookie) {
                        *l = None;
                    }
                }
            } else if m.cmd == CMD_REGISTER && got != want && got == Done(SUCCESS) {
                unregister(cookie)?;
            }
            if m.cmd == CMD_UNREGISTER && got != want && got == Done(SUCCESS) {
                // It ignored the type.
                if let Some((_, count)) = known {
                    register(cookie, 0, count * PAGE, pages(BIG, count))?;
                }
            }
            if m.cmd == CMD_REGISTER && !again && got != want && want == Done(SUCCESS) {
                // Out of heap.
                for l in model
                    .live
                    .iter_mut()
                    .filter(|l| l.is_some_and(|l| l.0 == cookie))
                {
                    *l = None;
                }
            }
        }
        good_calls()?;
    }
    println!(
        "nwtest: note random messages: EBADADDR {}, EBADCMD {}, success {}, bad parameters {}, not found {}, out of memory {}",
        seen[0], seen[1], seen[2], seen[3], seen[4], seen[5]
    );
    if !VERUSTY {
        println!("nwtest: note OP-TEE differs in {differ} of {MESSAGES} random messages");
    }
    check!(
        seen[..5].iter().all(|&n| n >= 50),
        "the random messages do not reach every answer"
    );
    for (cookie, _) in model.live.iter().flatten() {
        unregister(*cookie)?;
    }
    good_calls()
}

fn random_message(random: &mut Random) -> Message {
    let one_in = |random: &mut Random, n| random.below(n) == 0;
    let bad = |random: &mut Random| NOT_NORMAL[random.below(NOT_NORMAL.len() as u64) as usize].1;
    let mut m = match random.below(20) {
        0..=8 => {
            // A list of up to 1022 pages, sometimes with a mistake. Sizes follow below.
            put_list(LISTS, pages(BIG + PAGE * random.below(1000), 1022));
            if one_in(random, 3) {
                let place = random.below(8);
                let page = bad(random);
                write(LISTS + 8 * place, page);
            }
            let next = match random.below(4) {
                0 => bad(random),
                1 => LISTS,
                _ => LISTS + PAGE,
            };
            write(LISTS + PAGE - 8, next);
            write(LISTS + 2 * PAGE - 8, LISTS);
            let list = match random.below(12) {
                0 => bad(random),
                _ => LISTS,
            };
            let size = match random.below(16) {
                0 => 0,
                1 => u64::MAX - random.below(2 * PAGE),
                2 => random.next() | 1 << 40,
                3 | 4 => 1 + random.below(1000 * PAGE),
                _ => 1 + random.below(5 * PAGE),
            };
            Message::register(list | (random.below(2) * random.below(PAGE)), size, 0)
        }
        9..=12 => Message::unregister(0),
        13..=15 => {
            let mut m = Message::open(if one_in(random, 4) {
                unknown_uuid(random.below(256) as u8)
            } else {
                DEVICE_PTA
            });
            m.num_params += random.below(5) as u32;
            for param in &mut m.params[2..] {
                *param = [random.below(4), random.next(), random.next(), random.next()];
            }
            if one_in(random, 4) {
                m.params[1][3] = random.below(9);
            }
            m
        }
        16 => Message::new(CMD_INVOKE, &[]),
        17 => Message::new(CMD_CLOSE, &[]),
        18 => Message::new(CMD_CANCEL, &[]),
        // OP-TEE knows a few of the small numbers.
        _ => Message::new(random.next() as u32 | 0x100, &[]),
    };
    if m.cmd == CMD_REGISTER || m.cmd == CMD_UNREGISTER {
        // Few, so that they meet. OP-TEE cannot give back cookie 0.
        m.params[0][3] = 1 + random.below(12);
        if VERUSTY && one_in(random, 16) {
            m.params[0][3] = 0;
        }
    }
    if one_in(random, 8) {
        let few = [0, 1, 2, 3, 6, 7, 120, 122, 123, 127, 128, 0xffff_ffff];
        m.num_params = few[random.below(12) as usize];
    }
    if one_in(random, 8) {
        let param = random.below(2) as usize;
        m.params[param][0] ^= 1 << random.below(64);
    }
    m
}
