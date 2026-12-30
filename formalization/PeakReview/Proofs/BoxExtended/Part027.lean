module

public import PeakReview.Proofs.BoxExtended.Part026

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7614 leaves, numbered 209120 through 216733 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrllllrlrllrlrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8d69ad1ad35a0d8e6cd69ad070db1ad3535a6b41b1cd9ad350e0d69ad1ad35a1ae635cc3b31d981b1ab535a6b43969cb46ccd98d99cc0dc1ad35a35a6b435c9ae47663ac0d8d5a9ad35a1cb4e5a3666c6ccd81b03a74763b066c6b358d99c9ccd0d9ce39c0db074e8ec743363669b34d91b9c781b81d63ac2b4d99b31acd986b3670d66ce0758f0f1e06d8e9d1d3a03b1d8569acd8d670d66c7383c536c6c0356a6d34da686b935a359b31acd980
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad374e874e89b0d69ba743a5360f4e8e9d0cd87a7474e866c0cd69ad1da3b418
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r.r pass_llrlllllrrrllllrlrllrlrlrrl pass_llrlllllrrrllllrlrllrlrlrrr

theorem pass_llrlllllrrrllllrlrllrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r pass_llrlllllrrrllllrlrllrlrlrl pass_llrlllllrrrllllrlrllrlrlrr

theorem pass_llrlllllrrrllllrlrllrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l pass_llrlllllrrrllllrlrllrlrll pass_llrlllllrrrllllrlrllrlrlr

theorem pass_llrlllllrrrllllrlrllrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7b0cdb0d9bb03b3619b986cdd80d69bc784da1e8ad3ac5e3c26d035a6e9d13e3c186b4dd3a27c78304d69cb46b4d721acd9c359b38236c6c6d8d86f38d9c0dce0d9b60e97671b381b66e81b36d806d5a9ad35a0d8db3561c36ad4d86c6d68e0d9b8e70e9d831b64ece36707c7806ce71ce1d8ec18da7671b383e3c006b4d68e5a72d0dd9b071b386ecd838d9c1ba744e36b358e9d070dd3a271cd66b1d3a0e00
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b368d9b8366d1b3703674e1b3e3c2740d69ba744f3861ad374e89e78304d69ad1ad35a1acd9c359b382371c6e361ce8e70f8761cec06d9d3a0d8db61c36ad4d69ad06c6e6c38369b363a7431b56b463acd61f1e01b4d9b874e8636ad49d99b30f8f001ad35a35a6b43766c1c6ce1bb360e36706e9d138dacd63a741c374e89c6d66b1d3a0e00
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.l pass_llrlllllrrrllllrlrllrlrrll pass_llrlllllrrrllllrlrllrlrrlr

theorem pass_llrlllllrrrllllrlrllrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6cdc6c6e360e6731cce61b34db61c366c6db0e0356a6b4d686ce371c3671b386ce36700dab51cce4e6723719e31b8cf181d5a8ee38dc700d9b63636c6c1cce6399cc366c6db0e1b3636d8701ab535a6b4371c6ce1b38d9c3671b3806d5a8e67273391b8cf18dc678c0ead61dc71b8e00
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r pass_llrlllllrrrllllrlrllrlrrl pass_llrlllllrrrllllrlrllrlrrr

theorem pass_llrlllllrrrllllrlrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r pass_llrlllllrrrllllrlrllrlrl pass_llrlllllrrrllllrlrllrlrr

theorem pass_llrlllllrrrllllrlrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l pass_llrlllllrrrllllrlrllrll pass_llrlllllrrrllllrlrllrlr

theorem pass_llrlllllrrrllllrlrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4e71b361acd6c35a6b60763b0eb475a06b4d68d69ad0ec761d63ac035a6cd8d9b0d69ad86b4d6c0ec761d68eb40d69ad1ad35a1d8ec3ac75803d68f8ad0ae9d147ce2b479c568574e8a0eb475a1359b6386b36e9d070758eb075a3ad08
  decide +kernel

theorem pass_llrlllllrrrllllrlrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r pass_llrlllllrrrllllrlrllrl pass_llrlllllrrrllllrlrllrr

theorem pass_llrlllllrrrllllrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l pass_llrlllllrrrllllrlrlll pass_llrlllllrrrllllrlrllr

theorem pass_llrlllllrrrllllrlrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6dab0e371a36d866e3439ad35a397272e41b1b566b4d6838735a6a72d39683636cd69a870359a7334d686b9c721b86b59a3a361acd66c3a363ac66c1b33663666cc3666ce1b33660eb1e1d68eb0369ba740e5a6b46e33663666c1ce39c35b1ae1ad8d81cdab5036669acd1b3366359b3078f0eb1e07361ab536669b23966b2e436d8035a6b47339399c86cd3668eb466c738763363700
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b398d9cc3b1d83a744d98dab535a6b41c36731b398763b069b1b66b4d438399b31b635a6b4798f303ab51f1e01b36639ad35a3cc741d58f8f0035a6b4d68eb1d834d86b4d9b1d3a19b07ac758568f58e8ad0399cc733986ccd98d99b306b35b0d66b83ad1d680
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l pass_llrlllllrrrllllrlrlrll pass_llrlllllrrrllllrlrlrlr

theorem pass_llrlllllrrrllllrlrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d68f19cc78ce60e669ccd1d68cd8e70eb466c7380
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x72d35a3666cc6cce60e71ce1acd70d66b80e6b60d66c72d396872cdc71ce06e0d69ac6cce4d99a1ce3936787381b686b4d69ac373390dc0d99b31b337186b39b1c366736381d9b0eb60eb475a06b63a7474e81b3366366730db61c6e31b6c33718366c6b86b8d706b66c3363ac66c36c66c7336039ab535a6b406ccd98d99b30d99ce386ccdc703ad875c1d68eb40db1d3a3a740d99c9b3391b8cd98dc66cc1ae38dc70e66c6cd86cd8d701cd9ad35a00
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b66b4d6838db618db35a6a1c6da3439ad35a399c9cce41b1b5a6b472d35a0e1cd69ad1cce4e6720d8dab535a6b41c0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r pass_llrlllllrrrllllrlrlrrlrl pass_llrlllllrrrllllrlrlrrlrr

theorem pass_llrlllllrrrllllrlrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l pass_llrlllllrrrllllrlrlrrll pass_llrlllllrrrllllrlrlrrlr

theorem pass_llrlllllrrrllllrlrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x766c2f44d8dad35a35a6b41c366c6cd87b074e89cc6d69ad1ad35a0e0d9ac6e35a6b91e63cc0ed47c7806cd98db1ae4d68f31e60756a3e3c00d9d98d6cc3ac7660f84da1ad35ac6b61d98ecc1e3c26c1ec75856a3d63ac2b40e6731cce61b33718d99b8c1b366c35a6cd83ad1d680
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r pass_llrlllllrrrllllrlrlrrl pass_llrlllllrrrllllrlrlrrr

theorem pass_llrlllllrrrllllrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r pass_llrlllllrrrllllrlrlrl pass_llrlllllrrrllllrlrlrr

theorem pass_llrlllllrrrllllrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l pass_llrlllllrrrllllrlrll pass_llrlllllrrrllllrlrlr

theorem pass_llrlllllrrrllllrlrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cb93972366c733983c7666cc1c73386d8ece367038e670752f19cc6e339873398e9c74c0db8397338e670e6731d33981b835a6b46d686d8cdc636e19b8c3731c6dd4386d98e36cd5ad0701b6d41b53ad0e671cce1dc33c636d866e303700dab535a6b40
  decide +kernel

theorem pass_llrlllllrrrllllrlrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cce4e6730d9b1cce60d9ad35a1d8ec3b31d981b86da8d66b1cce63667303c1b35a6b43b1d87663b30370dad35a1acd6366731b33981b81d68ad3ad19cce98d99b630ec7606d835a6b4569ad35a35a6b43666d8e1b336c70758eb036cc039ad35a35c9ae40
  decide +kernel

theorem pass_llrlllllrrrllllrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.l pass_llrlllllrrrllllrlrrlll pass_llrlllllrrrllllrlrrllr

theorem pass_llrlllllrrrllllrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ad35a3b360dd3a3b1e6071b59ac6cd399cc0e1b8e9d8798f3036366b358e6731cce60781b3ce366c270d69b6731cce61e3b03680dad35a35a6b40d5ad1d91bacd60e3670e759b3071b383b66c31e1eb18e1b66c73398738d9b036c36cce6639c6cd81e01b56a6b4d680
  decide +kernel

theorem pass_llrlllllrrrllllrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.l pass_llrlllllrrrllllrlrrll pass_llrlllllrrrllllrlrrlr

theorem pass_llrlllllrrrllllrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6d4d69ad0db866c6db0e361ba6b46b4d6838d9c36b4d68d69ad071b380db6a0e6b4d686b98d730d9ac6e366078356a6b4e5a1b6ac38d8db61c6c39ad35a35a6b41c6ce1cd69ad1ad35a0e36701b6ad41b35a6b436726ce46e366371b303c0
  decide +kernel

theorem pass_llrlllllrrrllllrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r pass_llrlllllrrrllllrlrrl pass_llrlllllrrrllllrlrrr

theorem pass_llrlllllrrrllllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r pass_llrlllllrrrllllrlrl pass_llrlllllrrrllllrlrr

theorem pass_llrlllllrrrllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l pass_llrlllllrrrllllrll pass_llrlllllrrrllllrlr

theorem pass_llrlllllrrrllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d3a3a7433635a6b46b4d686b366359b4e0ece1d9c06dd3a03a7474e866c6b4d68e5c9cce4359b6386b36c707670ece036ce9d00f615a6cd366c3d83b38799b04dd3a21d8ec2b4e6731b3398763cc1dd3a19b0ee9d0cd826ce9d103d8eb42bb1d851eb475a15d8ec284e5c9cce46ce636730758eb08
  decide +kernel

theorem pass_llrlllllrrrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r pass_llrlllllrrrllllrl pass_llrlllllrrrllllrr

theorem pass_llrlllllrrrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l pass_llrlllllrrrlllll pass_llrlllllrrrllllr

theorem pass_llrlllllrrrlllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6d53969a9b8ce4d9720
  decide +kernel

theorem pass_llrlllllrrrlllrllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6d5acd0e34dd1c4dab1ad358d9b1ad81b1c9cd99ad360e343699b19ad89ad358d69c0d6b351ab5355a83667272d1ad98f306ce398e6b47581cd6c0
  decide +kernel
