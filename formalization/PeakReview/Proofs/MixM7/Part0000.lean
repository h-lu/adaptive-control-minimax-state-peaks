module

public import PeakReview.Proofs.MixedTrace

/-! Mixed root 7, leaves 1 through 3551 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M7

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def start := Work.root 7

theorem part_llllll : start.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce366cd84dd1ba16d4d5a6ad08d9ad1d68f41cce626e8cd6b43e15d299ab55310
  decide +kernel

theorem part_lllllrl : start.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d9b0ea72bcc4ea6d619cdcb3086e75136d856ada668d5a6ac39067e28faa29dc4ee0ec58b738b1ce3398d6355a875310f5a06d536a8ce6d951c0e716ba9d1c3acaa3a4cd5690
  decide +kernel

theorem part_lllllrr : start.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7968dcb90e9c3a6d61cec0e71b58db217a7509aec4d68e5a762f11d3b0b69d842da6cd8f169e2c11ada4bd3684d96ba496cd69d29ad350874e8d3d86d0d673391cd3a686d8e26b58e5a762d0f8c71b3669cd8372d00e35ad1b4729ad33b84da5e23a5d2399ad46b5111aceb458ec5a735b0bc43c5d35a36bc63839c19d4ea395e630ed43c59ac74b4e961cd8f0e6b4760d6a399a9b686cd3b06b06b4d59e2b036036c9b4749b4d6a3a741d3a2e9d44d96c8e9729ad2d945365e29d32d9b146e3b168eb4359a6d4ea34cd44d399a9aa680
  decide +kernel

theorem part_lllllr : start.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r (by decide +kernel) part_lllllrl part_lllllrr

theorem part_lllll : start.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l (by decide +kernel) part_llllll part_lllllr

theorem part_llllr : start.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1cdb0e78636b4d6869ae4e99b3835b278b4e36740db80
  decide +kernel

theorem part_llll : start.l.l.l.l.ok :=
  Work.join start.l.l.l.l (by decide +kernel) part_lllll part_llllr

theorem part_lllr : start.l.l.l.r.ok := by
  apply Work.checked _ 0x1dc3c3b4760f36c1ce7076723b360371ce1b361b3636730d9b61b35b01ce8e70e71b0db361b1b36366c366c1b64d8d9b1a9b3606b9b8639c5b4e6c39b035b8dc31ae71ce1b200de8e89cec3c3c635cb1f0b4e6b91d8d9ac1736d087c62e674d6b0e5d88f46d07074d6a3f1206d8dc2db1cdc1ef122f121ad9b136574da3620
  decide +kernel

theorem part_lll : start.l.l.l.ok :=
  Work.join start.l.l.l (by decide +kernel) part_llll part_lllr

theorem part_llr : start.l.l.r.ok := by
  apply Work.checked _ 0x73a3c5b0d9d8f06cd8e6c36c6cd86e39b00d9b361ae78639ce8786d35e26ceb443673601f8d0378c739ce1dc06e58dce34e71b806b9c5f08d9e71078ced18ecd876c1d68c366c6d8d7306d8e6d06cd8f19d689d33a60d9b1acd606cd8e71b0d9b86ccd98366b478bc6371b19b6363c03666cd1b38d9b06cd8f19e89cd8ceb44039ac6b4e9b61680
  decide +kernel

theorem part_ll : start.l.l.ok :=
  Work.join start.l.l (by decide +kernel) part_lll part_llr

theorem part_lrl : start.l.r.l.ok := by
  apply Work.checked _ 0x6b4e5c5b4da35b239721e4b9c6e4da1caf1c41d38eb43c35aec3a709ae9b9c11e32f4784d6ce1cda1b4976399b63c0d6c6b9086cdc69e8d82d9cda351078d4d72b40d74ae674973a34d692528
  decide +kernel

theorem part_lrr : start.l.r.r.ok := by
  apply Work.checked _ 0x1d8e34e761b835a7706adc68d6bc4d9a074ea1cb8e70db8e1b9e41b356cd06dc6c35b28395b286ced18ec675a3b03c7b07c1b4d9e9b0f035b8c738f0db1b1b1b6c36036c735ce301b636c3b1c39b1d37303a6754e86cd1b34e6c36a6a729b3568e5b20d6a6ad941acd639b1e1b4db623b906ce968ed0d69b39e0b647596b2000e79c1b67381d4e86ce6c7360d9b361ad60d99b1adc361ad34e9d8753ac1b06b40
  decide +kernel

theorem part_lr : start.l.r.ok :=
  Work.join start.l.r (by decide +kernel) part_lrl part_lrr

theorem part_l : start.l.ok :=
  Work.join start.l (by decide +kernel) part_ll part_lr

theorem part_r : start.r.ok := by
  apply Work.checked _ 0x1cd36371749b66c2d691b33b1e1b0d9b1cd86b9b41b36366e0db4d6806cce5a1d3b60ea36e37070d69cd8e6c1acd46d8db0da70d8360
  decide +kernel

theorem part_top : start.ok :=
  Work.join start (by decide +kernel) part_l part_r

theorem checked : verifyTree (mixNode 7) 120 (mixRoot 7) = true :=
  from_source 7 part_top (by decide)
