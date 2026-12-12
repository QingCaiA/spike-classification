import Solution.Checker

namespace Spike.Trace

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem cert_9_18 : Bad 9 18 17 1 0x0 :=
  verify 2 0x800000000002000a60100 (by decide +kernel)

end Spike.Trace
