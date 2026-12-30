module

public import PeakReview.Proofs.MixM4.Part0051

/-! Mixed root 4, leaves 1021254 through 1040943 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrlrrrlllllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1cb3699a366c6cd86cd8d9b02da71a6b4da36986cd8d9b0d9b1b3604e66e5d2385aba668d9b1b386cd8d9b023a66dc63a16ae998d9b1b31b36366c09b362d6c4d9b16cd88e676310d69d1a6ad368db4986cd8d9b0d9b1b3605ad35a369c35a6b46d2d368369b1b361ab94da366c09cb6a6366c6cd86cd8d9b02da669ad368e986cd8d9b0d9b1b36046b5b1b361cda0dcc3a66cd8d9b0d9b1b3606b69ad1b80ba666b4e8e61b36366c366c6cd8139b361b5a385ae66366c6cc6cd8d9b020d59ab1ab35872b4d58d59ab02
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad8d9b0d6c6d82e59d3346cd8d9b0d9b1b3604d6c5ad89ad8b6c474cd7638742366c5b3626cd8b66c474cdce8c7426b58e35b16d4366c5b389ad9b103b1b61d3b05d334e99d30d9b1b361ce366c09b6c362d5b34738d9c3a71ce0476366c3b1b360b5b36366c39b41b9874ce66cd86b66c0d6b35b0e6d0136c5b62762ec474d9b0de31d0837169b2c6cb36586ad4d5a367169ae2d02
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlllllll part_llrlrrrlrrlrrlrrrllllllr

theorem part_llrlrrrlrrlrrlrrrlllllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ce62b5366b456a366c56a6cd62b50e67315a9ad35a2b651b362b535a6b456a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllllrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd6c68d9da0d9b1b60db361b1b59b0d6c1d68da3c7606e4d8dc9b60dac75a1b36c02d9b46cda61b36366c1b34d966b4a3669b350d9a6cd1b34d9a04da5ada46e91acd6b62396c1e339c366c3a71b387339816b4da5a35a790d69ad1b3683574a6d1cce61b2b65359d28d9a730236719b631b3636366c6c16cd8da366c6c369b1b361ad368d8279366c6b61b36366c0dcb69836c6cd8d9b0d9b1b360735a6d1b3635b00b69c69b368e61b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllllrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b534db48f46369b4d1ccf40f1c6e1b361b5b0d8f470e71b02d69ad2d1ad3d21ad35a3674d072b694d6a366c395b29cada51ad3981374a674b5d23a1b36366c366c6cd816d2d36d23c98d69d2d1ad3a0d9b1b361b4d8d9b023c66cd8d9b0d9b1b3606ba6b4706ccd9b1b361b36366c0d6b6366c35a6b6016d3a34d9b4730d9b1b361b36366c09b68d9b0e6b4e35b1b41d82d674cd1b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllllrlrrl part_llrlrrrlrrlrrlrrrlllllrlrrr

theorem part_llrlrrrlrrlrrlrrrlllllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllllrlrl part_llrlrrrlrrlrrlrrrlllllrlrr

theorem part_llrlrrrlrrlrrlrrrlllllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlllllrll part_llrlrrrlrrlrrlrrrlllllrlr

theorem part_llrlrrrlrrlrrlrrrlllllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d336cd87670399ad9b0db360367663b0733b387980b65a6da474c6b4d68e6741e336366c369b1ccd813746ce61b8dd05e9334da791d30d9b1b361b36366c08d6da386cd86b6cd875c0dcc173336668d9b1b361b36366c09b362d69ad0d9b16cd88db8c746b5b1b361d3683b043669ac738e70d9c16ce8d9c3671ce0da6d1b4dc1b36369b026cd8e70ba7474c74e3a61b36366c366c6cd811cecd0f8371c2d9c66d8c6cd8d9b0d9b1b04d9b1b361b366c173366c6cd86cd8d9b036d35a370399b38d9b0e66cd81ad9b1b361acd6c020d9b1b615b29b362b651b2e4d9722d69356a6b516d8872ad94e55b38a3671b15b29b362b6502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllllrl part_llrlrrrlrrlrrlrrrlllllrr

theorem part_llrlrrrlrrlrrlrrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrllllll part_llrlrrrlrrlrrlrrrlllllr

theorem part_llrlrrrlrrlrrlrrrllllrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e2b4dc568da6cd856a6cda2b50e55a9cab51b36366c2b5366c56a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d3a3a74369d1d3a0d9b1b361b38d9b02d735b09ae46bc4d9686b6cc4d7235b989b2e41ccadb1d85356d3b0a35a715b363673829b2b56cd14356a9ab546cad9b1b614d5b36368a04ea71d4e1b36366c36cd816b4d68d969b690d69ad1b2d36836a6d46b9361b4da36ca6d408da751d6a31d3a8eb2741b4d8dc6c366c6e3605ad35b168da5a6da435da26cd8b46cd8b4da5a0da56d629ab51b39361ccad99b3614d5ad4a3966d29b3502754d6cd8d983a6b366c703a9ae71b074d6cd8e602e969e91e4c6cd2d35a3969d06cd8d9b0da6c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4ec8db6270d69d1b4ec8369b1b361b36369b02d69b4b46d2d374872dc4d68d69b4b41cad4d68d69b0dc56a6ad46d4ae5356a04ea6753a86cd8d9b0d9b1b3605cb4e8e98d69ad1cb4da0d9b1b361b36366c08db499a6b4f23d186cd8d9b0d9b1b3605d2d3723c98d69d2d1cb4f20d9b1b361ad4d8d9b026d7238ea6ccd9b1b41b5c82e999ad3a391b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrllrrl part_llrlrrrlrrlrrlrrrllllrllrrr

theorem part_llrlrrrlrrlrrlrrrllllrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrllrl part_llrlrrrlrrlrrlrrrllllrllrr

theorem part_llrlrrrlrrlrrlrrrllllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrlll part_llrlrrrlrrlrrlrrrllllrllr

theorem part_llrlrrrlrrlrrlrrrllllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d3a39c2e99b1d3361b36366c366cd813761b16b4d68d9ce1b39823a6ce1ce174cd3a674c366c6cd86ce366c09d8ba4e9748d731d1ad8d7304374c5b36366c367386cd826cd8b66b1b3636c11b362d9b1b361ce3670d9ce04dd1ba16b635b0db1ad820daa6d474cb66c4e95b3886cd8daa6d502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrll part_llrlrrrlrrlrrlrrrllllrlr

theorem part_llrlrrrlrrlrrlrrrllllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b35a366c2b94db31b85728d9b1b361b36366c15cd8a6cd8d9b0d9b1ad360adc50db1e15b8a6ce2b7146e366c367382b66c536c6cd86db056e370a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36a8d99b66c0d9b1b360da6cd8f11d36676306b66366c6cd3660dcc6b4d9b1b3601b4da3a6cce47399d8c02d9ae46cd9b186cd8d9b06b4d4db19cc5b26cd8d8d9b0b0db8d86c6cb6c6c35a583669aad365586d9b0d8db361b0135b362d91b56b1c1ad6c8dad81b35c9b4399d68f0366c6cdc9d016cd8bd1366c5a356b1a735b10d6d626cd8bc46d356b1a0d99b345b1ccd3671b0a6b52e70d5b3146b5366c356b139b361b4c1accb4e71c73853996a7334d9b0a396cd86ca6d2da6d0d6a5808
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d35a366d90d9b46cd835aa6d946b66c4db3306d36a369b503935d49cb66cd846cd5721b35d2366c1b8d8adb1b14d9ce1b3615b366c367360a395726cab1ce38e70ba6366c6c6cd858355aa6ccad99c51ad8d656cb4b01d38356b46d9b16c86b5a36b506cd58d9ab4366c6cd8172d6c6cd8d9b04d735c2366c5cda89b4d8b90d6cd99b09adb11ad6cc4d9b16d88366c6d856cd9b0d9b0a6d362b67386cd851b36366c2e4d9b1b361b38d9b05366c6d1726ce36639c7382c1cab6c714d95b638a359b15b3636629ccad9cc6cd85808
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrrlrrll part_llrlrrrlrrlrrlrrrllllrrlrrlr

theorem part_llrlrrrlrrlrrlrrrllllrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b35a34da6cd88e6b3587a0d5a6b366c46b6339ab580d9b3366c1ad6366c1b5b0e6cd81da36b60e781ada70d66b1b383731ab58d71b40e6b3586d399cd07636b5802d726cd8b46b358d3a6b621adb135e2369ab58d06b36662e359b3314da96c6d4a35a9ce1ad62739b0e4366c66cc5a6cd8cd98a6cce668b64d9a6cd8d851cb9c3653696cd86b5281396b35a3a1d1b3366c5ad88dab58c1b398d9b0e66d8e1b3605ad8b4e6b6239ad89e0d726b62d1ab58d36b620e672731e3361b4b8da535c6a36c7278c08
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3396cd88d5ad35a36a83659ad1ad9b16cd88399b3361b4e39b1b81b3568e66ce4da02d789b362d1b362d369ad886d8ba6b366c1396e2366c5e26cd8b41acd9b0ad9acd853695d28d6ad19ad5a273390d9b1b36166cd68d9ad0a6b4d68b3669b36147334d9cc2e359a6cd8d98535b345c6b668a04
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8b6c4d9723569ac726cda6c435b49b2e46ae4d9b3620d966cd8d9b0b46b366c6b45a1ad38d9b1d8399731b2e64736c0d9b386ad365a8ec6d806ad6c6c535b328d69b2d35a391b4d5b26b476300b9ad616d4d9a6cd8d8272db4472dc4da6c5a1b3668b5731b3636366c139ac5b5399b1cce608e5b5a26cd8b6d106cd8d9b0d9b1b360b35a6b46b4d6c14d9c6cd86ce366c166b4d9b0d69b360a366c6cd86cd8d9b059b36366c366c6cd829b336366c6cc2e3666c6cd8d9850d9b1b361b36705a6b4d9b0d9b360a738d9c367382d35b1b361b366c146cd8d8d9b1b0b6366c6c6cd8d853671b361ce36705b86cd8d9b0d9b1b360a04
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrrlrrrrl part_llrlrrrlrrlrrlrrrllllrrlrrrrr

theorem part_llrlrrrlrrlrrlrrrllllrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrrlrrrl part_llrlrrrlrrlrrlrrrllllrrlrrrr

theorem part_llrlrrrlrrlrrlrrrllllrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrrlrrl part_llrlrrrlrrlrrlrrrllllrrlrrr

theorem part_llrlrrrlrrlrrlrrrllllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrrlrl part_llrlrrrlrrlrrlrrrllllrrlrr

theorem part_llrlrrrlrrlrrlrrrllllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrrll part_llrlrrrlrrlrrlrrrllllrrlr

theorem part_llrlrrrlrrlrrlrrrllllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd3668e71ce1b39c0b5a746d3b21b4e8e9d06d36369b0d9b1b3604d9b1ce174e3a63a71d30d9b1b361b36366c08d9d386ce9c1ae635cc16b4ec8dacd61e0da74753a836e46e8736b60de06cd8db46e809b366c39c2ec9c78c74e3a61b36366c366c6cd810d66c6cd8db05d3a3a70e74730d9b1b361b39c09b3670ba66c74cd8738d9b0d9ce046cd36731b360b9d1ce1ce3986cd8d9b0e6c6cd8139c7385ccd8d9b0d9b1b361ce367020d57638a6aec651b363c2b66c6cd8536715b36366c286d4da8d5d8ca6adb1c502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrrl part_llrlrrrlrrlrrlrrrllllrrr

theorem part_llrlrrrlrrlrrlrrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllllrl part_llrlrrrlrrlrrlrrrllllrr

theorem part_llrlrrrlrrlrrlrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlllll part_llrlrrrlrrlrrlrrrllllr

theorem part_llrlrrrlrrlrrlrrrlllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b362d9c4d6cd88e676384da5c6b62e91b670d88da669b38ba61b362d9c4d6cd886d3959b32d40e9b361bc63a16ba66366c6cc6cd8d9b026cd8b5b1366c5b3623674c46cd8b671366c5b3623674c4ea66b62e86cd8b664d6ce2035a6b46cd8d9b02d9d8c5b5369ad35826d6c36cd82d9b11b362d9935b3623674c4e59b4b46e63621aba66366c6cc6cd8d9b02e666b4e8e46b4d9b0d9b1b3604d9cc5b5359a6b4d608d9d316d4d669b34e609ad8b6935ad88d9cc41ad35a3669ad04
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x72cda71a366c6cd86cd8d9b02da669ad368da61b36366c366c6cd81399b696d30f05aba668d69b31b36366c08e99ae6d18e85aba66366c6ce1b36366c09b362d6c4d6cd88d9e63843969e4731ad8b4d68db4986cd8d9b0d9b1b3605ad3968da7435a6b46d2d368366c6cd86ae5368d9b0274cd6b1c366c6cd86cd8d9b02d699a6b4da36986cd8d9b0d9b1b36046af266366c6cd86cd8d9b02e99a6b4e8e61b36366c366c6cd81399b5c8e16ae998d9b1b31b36366c08359ac6b3586acd58d59ab02
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae7463a396cd8d9b0e9b41b7182e999b4e346cd8d9b0d9b1b3604d9b16cd89cb66c47638d6d35b0d87608d9b16b4d686cd8b66c476335cda387426ad68e8d9b16b58366c5b3626b66c40f499b36366c366c6cd81ad6c6cd873681d6c4e8d9b1b361b3366c0f19b36366c3671b360172d3c8e635b169ad1b4e0d9b1b361b36366c09b5c8d9b0e6b66c6c1b5a0b966d3346cd8d9b0d9b1b36046d8d9b0d6d35a370742d5d331b36366c366c6cd81366c5acd686cd8b66c474cdce8c7420d9672c72cd61b2b4e568db166cb02
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrlrl part_llrlrrrlrrlrrlrrrlllrlrr

theorem part_llrlrrrlrrlrrlrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrll part_llrlrrrlrrlrrlrrrlllrlr

theorem part_llrlrrrlrrlrrlrrrlllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab699a35a6cd86cd8d9b02e99a6b4e8e986d68d69ad04d9b5385b58dc23a66b663a16e58d9ac6b4d6826cd8d6c36cd82d9b10d69c74c6cb4d68e5a741b36366c366c6cd816b4da3698d69ad1ad36835a6cd86b36366c09ad6b1c366c6cd86cd8d9b02e99a6b4da36986b4d68d69ad046b369c68d9b1b361b36366c0b699a6b4da36986cd8d9b0d9b1b3604e66e5c8e16ba6635a6b1ad366c0835a6b3586acd58d59ab02
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ae63a35b1ad82d66d38e46cd8d9b0d9b1b3604d9b1ad8735b05d335b31d08d9b16cd89b362d9b11d335b4da387426b62ea35b16ad60d9b1b361b66c10d6c6b61ad8d6c174e8f263a7474e0d9b1b361b36366c09b5b0d8b59b346ce366c39c6ce046b6366c35b1b60b9674e346cd8d9b0d9b1b3604d6c5ad89ad8b5b11d335e31d083659cb1b2ce586ad3568dc5a6e2d02
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrll part_llrlrrrlrrlrrlrrrlllrrlr

theorem part_llrlrrrlrrlrrlrrrlllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6acd58dc569b2b0dc569b2b1b6366b42b53a6b456a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab5a34e6d236d470d9b169ab58d1b5366c4dad40dc69cc6e361b4d9ad0da636d1b0ed1c7380b5a6d2d1d2d3721ae4d68d9b169b5341ab53635a6c35ac56e29cae51cae53668137299b52d7237486cd8d9b0d9b1b3605cb4e8e98d69cb472d3a0d9b1b361b36366c08
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b362e4d6c5a359ad469cd6c439735b309b362e46cd8b9359ad1a0d6cd166b668a72ce51b4dc36936c686cd8d68b4e66c6ce7053659ab668a3569b2d91d8dc86ad3665b231b58e6d0dab180b9789ad1ad36968736b0b69b34d99b04e5b88d789ad06cd35a6b0ad4dac56a35b3456e29cae50d69b361ad8d9b056ca6b36366c6cd82b651b336366c6cd82b6c6d685356ccd856d9a28136966ba46b6a61b362d935a35ac66b6906cd8d9b0d671cad1b8e35816b4e968e969b90d726b46b4e9683569b1b361b52b5356a395ca6b408
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrlrrll part_llrlrrrlrrlrrlrrrlllrrrlrrlr

theorem part_llrlrrrlrrlrrlrrrlllrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d2d372372635a6d2d1b58d3748366c6cd86ad4d8e66c0b5a72d1cb4e86b4d68d69cb41acd8d9b0e566b1ab53604ea672b5a36a1b36366c366c6cd816b4e3935a6b46b4e0d69b361b36366c08dc99a6d4d3723c61b36366c366c6cd816b4e8e98d69ad1ad3a0d9b1b361b36366c09b5a38ea6b638d6c706e5c82d5b4cd1ad366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrlrrl part_llrlrrrlrrlrrlrrrlllrrrlrrr

theorem part_llrlrrrlrrlrrlrrrlllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrlrl part_llrlrrrlrrlrrlrrrlllrrrlrr

theorem part_llrlrrrlrrlrrlrrrlllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrll part_llrlrrrlrrlrrlrrrlllrrrlr

theorem part_llrlrrrlrrlrrlrrrlllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0ae5366c56a3596c9b2d6916d89ab535aa2d90ec656e29cab7146cd8d9b0adb14d9b15b4a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x74ce63a66c366c6cd86cd8d9b02d726b46cb4dad886b4d68d969ad06ba6536a8dc9ad68c74e60db29b51b99636ac04dd1ba1ba37416b4ec8dad89c35a746d3a8366c6cd86cd8d9b023b1c6cd9b0db360763366cd86d9b01d335b361d9c0e99ad9b0db3805ad8b4e6b6236ad61c366c5a6b46b4d9b136d20ec6c738738d874d96c39b83b1d873809ba36730dd1ba0b6d2669ad3c8f261b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d938f18e9c7630d9b1b361b36366c0b5b169cda47369386b4d968d6c5a736907336399b0d6729cd1b634e604e7661bc86eb0dd605b9334d69b91ba4c366c6cd86cd8d9b023c66b8d9b0e6d06e361d68ce66cd86b66c0d6b8d9b0e7405ba4cd36969ba46da8c366c6cd86cd8d9b026cd8b66c4d9e316cd88d738e1d8793366c6cd86b635b035cda3810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlllrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrrrrl part_llrlrrrlrrlrrlrrrlllrrrrrrr

theorem part_llrlrrrlrrlrrlrrrlllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrrrl part_llrlrrrlrrlrrlrrrlllrrrrrr

theorem part_llrlrrrlrrlrrlrrrlllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrrl part_llrlrrrlrrlrrlrrrlllrrrrr

theorem part_llrlrrrlrrlrrlrrrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrrl part_llrlrrrlrrlrrlrrrlllrrrr

theorem part_llrlrrrlrrlrrlrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrrl part_llrlrrrlrrlrrlrrrlllrrr

theorem part_llrlrrrlrrlrrlrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlllrl part_llrlrrrlrrlrrlrrrlllrr

theorem part_llrlrrrlrrlrrlrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrllll part_llrlrrrlrrlrrlrrrlllr

theorem part_llrlrrrlrrlrrlrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b664ea3ac70e9d1d3836c62d9b16cdb189b362d9b11b36368ba746e1359b9c3621ad93665c8d9b16d26cb66c41ce366c366c13a65cc9ccb645ad2e4db362366e63626d5a9ab50365a6b66c46cb66c4db4d88367386cd823b389d86c7569ad0ec361d4e8bb1c616d8db0b6c6b61d8ec135a6b473670d88d96c6cb646b6366c36c6d826cd8d9c5b389b38b9c40d9b16bb189acb66c46ad35a3a71b1366e70d8836a6d46ad6744d5ace886ce9d409ccb6a6d0e65ce0b5a6b16e3626b99cc6e611ce1ab64d5a8e96cd89d2e90d9ce2e71399738836c6e06cb66c4db6362363666cd89b66c6d8473810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d5a9ad136c8b5b2d356c26d71136c9b45b69936a239974c732e646b66c4e5a1ad8d9c5cc9b38b67106cb91d334e71730d9b16d31b362d9c43a6acd99683586cb64d96c8e99d3a1399ce2e7139c5ce20dc6e0e65d31b2d91b362d9b1396cd886b636716a6ce2d9906ccd904
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ce65cc9ae6436ad8d5a839c35a7174e8e9d0e9d1d3a0d86cba674c733a61836d8d89d9a1b1b65cc6cb643ab4da0e60b66c5b36274b66c46b66b61b83cc3a66b66c36ce06b66b61b809d8bad0ec5d88e6cd8798e11b3635b0d9b1b606cd8b5a6d0d9b16cd88e96cd89b718ba435ac71b62d6b06cd8b671366c5b3620d9b19b36306d9c362d9d98e86b6ce1d81b39c36798e813a5d272e46b63a36c6d82399b361cb66c0d9c5b389b38b6711b5b46c3a35b66c3ac1b7182762eb0e9758366c5b362762d9b106cd8d9b0d9b1ad804
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrllrrll part_llrlrrrlrrlrrlrrrllrrlr
