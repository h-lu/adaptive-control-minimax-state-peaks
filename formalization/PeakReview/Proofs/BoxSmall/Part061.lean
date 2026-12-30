module

public import PeakReview.Proofs.BoxSmall.Part060

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7842 leaves, numbered 472565 through 480406 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad3599b36360d69ad9835a6bb19e261d35b303d14d66d8e1acd9c1acda70d66ce075a3ad08d6d366c1d876c3a1ad6c6b0ec3b311d2e93a586dab0e3718db1c6cc39ab3561c6d8e1cd68e3670367899cc6d358e6b41b336399cd81e2ccd98d699ad8d60d6cc6b66c00e9d61d3a1d3a3d066b3670d66ce0d66ce1acd9c0eb47a1e3d01d2ce9635a3671cc73361b638e70d9c706b63b0d6c760d6c761d3a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6ccd8d6c6b1b668366c6ccdb0359b1b396336c6b06b63666d3603ad987a1e8f40e6731cce61b33663666cc1e66c3b360eb475a0366d8761ad8f06ae6b43b0ee1c1d6c63a3b313acc71d21cb93972399cc7339836c6c6c6e386cce36706cd8d36366c6e0d666c6cd8035b1ad86b63b06b635cc3a7607a2c7339399c8e6731cce60ecd875b075a3ad01e2e4ec58d9a3969ad1ccd8e66c1b38dc3671c366c6b61ad8e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x75a3f0af450eb475a0ceb1d61d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b3a7474e838e6b4d68d69ad070e74e8e9d071cd69a9ad35a0e0e9d1d3a1d3a26c6cd69ad0d99c9b3391b33663666cc0dc1d3a35a6b43a744d8d9ad35a1cce4e6723666cc6ccd981b80d69ae4d72359b31b3660eb1d61d63ac0dc1ad35c9ae46cd98d9b30758eb0eb1d606c1ecc7661d9c3b3819ba4c36766359b30ecc7660cd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d69aba761d274e8c61d3cb34c1d35e8ccc3a75069ad35c9ad1acd98d6730763b0f1e07383569ad35366c6ce0f1637035a6b366366b0d66b61cd683c5374e874e886b4d9b1ce1cd68e7069ba743603ad1d6875a3d00d69d3ac3a4e74633569ab3634d86b4d699b06b4d9e266e98c35a6ccd981da3d0f47a00fa8f43d1e0cf5a3ad0f47a0ce9d1d3a187d1e1e2674e8e9d0c1f47a199d63ac3d830eaec761d8f06061b3d166759d2e930d69ad983ad9875ac0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b66b4d6838db61c36cd69a871b68c39ad35a35c9ae41c6d5a9ad350e1cd69a9ad35a0e36cd87036731b361d63ac1e29cd1b34d9399b1b2359c7274e390e6cd69ad01ad8ec39b1d834e68d9cb1cb3961cd9ab01d63b0eb1e0cdd3a18d9c71b8e1ae38f1c1ce33d186cd69ad0d69ad1ad635b00ec7878f066e9d0c72e4e5c8d6366ad46acec600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7668e738d8d9c371b86ce039b672c0da6ce5c9ce39076d03ac6cd9e1ce1cf0e701bcb39606cdc72e4e583cd80d73a3c3d131d9a6c1d663a86b58eb4c3a740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad369b3b1d8763c035a6cce71e3c3c40d9b3661ad3673303d1e84d66d8e1acdb1c1b3670d66ce075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b398d9cc3b31d983398e6731cce46e33c63719cc1b38e670d9c6ce0d9b1b4cd86b6399b01cd5a9ad35a036731b3987663b30763b09cd1cce4e668d99cc6ccd83671b386b361ad366c35a76039b35a6b403ac758758eb0674e8e9d0c6d8e3b470d9c6e3836c6c766c386cd8db1c0d69b3361ad359b06b4d66cc35a6b60356a6b4d686b935a35b31ad9807670ece0eb1d60ce974e863671b386ce39c1b38d9c3671b81ad35b0e9d83a6b61d3a06acd69ad0d69ad1ad98d6cc00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b66ad6838ee1c36cd69ad071db0e0dab5a35b1ad81c766c38735a6b46b635c838db5356a1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x763cb939720dd83ce1b671b8e1b38d9c073b372039dc9c1ec1d8dce367839c73c039dc9b00f1999b39b0da6b60ed876c0c6b4d3a76686f06db0f0736c3d836d1e074ecc3a4e9d1d206ad69ad874d6c1d6c3d068d7638f13b1748e96681abb1da1e3c18d6673a3d83b1c371e876383d19a0d7a3d0f44c6bb1749d2c680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6d39be10da6d378ec3c7803cd879b03ad1d684d66d386b36c707670ece075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b97272c36acd5a83b1da0dad1b5b06d83cb3961b969a9ccd8d9c0736b606cd8e6acd960db6036699b363670d66c6ce0e71e1e21ad9cb1b341ab9672e468ed341acd67873873b0e7068f2ce58d6835cb93631d980e5c9cb91e3398f19cc1b56a35a7474e836369b3561c36c6ba46c7368e0d69ad1ae4d68763b0ec781b1ab356a365a9b38e43706b4d4d69ad0d8d8d6c6cd86e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd8d9b370e70e6c7381b5a6b46b4d680d99b1b8e719e30dad335a74035a6cf1e1e236763b0ec7601ab4d9c69b63b1d1d8ec00eaec761d8f061d78bc4c1d68eb40e6731cce61acd98d66cc1e66c3ccd83ad1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cce4e6723c6731e3398366b4d686b4d68e9d06c6d8d69ad1cb4e5a0e1ad5a8d69ad1d3a0d8db1ad3535a6a1c1ad35a35c9ae43ac758758eb03635a6b472d39686cce6366723666cc6ccd981b835a6b46b935c8763b0eb1d81b1ad3535a6b436669b3346cce6359b03700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6d8f60db1e0dc7a1d3c0f458d99d8c6ccf186ce3b1c3671b381b366c35a6b60eb61d6c039672c6b47336399b0e71ce1ce360d9b1d86b6386ccd8ec35b1c03a74749d2e91a6ccd98d99cc3671b386ce39c0e6b473a1d68f406b3365c9b8e391ce393b172039e1ce1ce3c19b38db1c3671b38369b361ad366c0eb47a1e8f4072cd8d63b1c738738e1d8ed0dc39b8781ab663b0ec7435ac761d3a01d2cd335c6ce1acd706b4d9b0d69ad81e8f43d10d99b8e393b1c788ec5d274b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d8f360e760ee4dc86da9ab50763b03b1b6a6e41bb07670dab5a365ccd80ec79b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd8fc31b7474e80d9b1b9c73878e7036b4d68d69ad00da74de3b0f806b4df0c6cec761d8ec00f63d0aec75851f47866758ec3d83075a3ad0399cc733986b366359b3075a3ccd83ad1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0ceb1d61d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3398e6730db1c6e31b8e37183671cdd3a0e1b38e6d8706b36366b4d686b4d68e9d06c3666c6cd69ad0d69d1d3a0d80
  decide +kernel
