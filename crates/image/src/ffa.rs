//! What we ask of TF-A's dispatcher for FF-A, `spmd`, at the start. Any answer that we cannot go on with stops the boot, since
//! later it would show only as something strange in Linux. The numbers are those of the manager, but for two that no
//! other part needs.

use verusty_manager::abi;

use crate::console::println;

/// The start of a core is over. entry.S sends it.
pub const MSG_WAIT: u32 = 0x8400_006b;
const SECONDARY_EP_REGISTER: u32 = 0xc400_0087;
/// FFA_SUCCESS for calls of 64 bits.
const SUCCESS_64: u32 = 0xc400_0061;
/// The endpoint number of the manager, in all our answers.
const OUR_ID: u32 = 0x8000;
/// PSCI's CPU_OFF.
const CPU_OFF: u64 = 0x8400_0002;

/// One call to TF-A. x2 to x17 are 0.
fn ask(function: u32, x1: u64) -> [u32; 4] {
    let mut args = [0; 17];
    args[0] = x1;
    let x = smccc::smc64(function, args);
    [0, 1, 2, 3].map(|n| x[n] as u32)
}

/// Which dispatcher TF-A has: true for `spmd`. The one for OP-TEE does not know the call.
pub fn is_offered() -> bool {
    let version = ask(abi::VERSION, abi::OUR_VERSION as u64)[0];
    if version == abi::NOT_SUPPORTED as u32 {
        return false;
    }
    let (major, minor) = (version >> 16, version & 0xffff);
    assert!(
        major == 1 && minor >= 1,
        "asked for FF-A 1.1, TF-A answers {version:#x}, which is no version that we know"
    );
    // The number is in the manifest. With another one TF-A would take our answers for wrong ones.
    let [answer, _, id, _] = ask(abi::ID_GET, 0);
    assert!(
        answer == abi::SUCCESS && id == OUR_ID,
        "TF-A says that our number is {id:#x} (answer {answer:#x}), not {OUR_ID:#x}. See spmc_id in the manifest"
    );
    println!("TF-A speaks FF-A {major}.{minor}, so Linux reaches us that way");
    true
}

/// Tells TF-A where the other cores start. If it refused and we went on, they would start at the first byte of the image, and
/// clear the memory of the kernel.
pub fn register_other_cores() {
    extern "C" {
        fn ffa_secondary();
    }
    let entry = ffa_secondary as *const () as u64;
    let [answer, _, code, _] = ask(SECONDARY_EP_REGISTER, entry);
    assert!(
        answer == abi::SUCCESS || answer == SUCCESS_64,
        "TF-A refuses {entry:#x} as the entry of the other cores (answer {answer:#x}, {}). Is binary_size in the manifest too small?",
        code as i32
    );
}

/// TF-A says that this core goes off. The manager has the answer.
pub fn is_core_off(x: &[u64; 8]) -> bool {
    x[0] as u32 == abi::DIRECT_REQ
        && x[1] as u32 == abi::FROM_TF_A
        && x[2] as u32 == abi::ASKS_POWER
        && x[3] == CPU_OFF
}
