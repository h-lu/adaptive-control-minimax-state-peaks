module

public import PeakReview.Proofs.BoxSmall.Part063

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7505 leaves, numbered 495807 through 503311 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ceb0e39c70e7471b3836a6d46ce3670d9c6c6ce381b6c1b3672c3706cd58e5c9b2e4370d9b46e035cec1ad86b9c35b072e4ec7876383a3566b4d686b363666c6ccd0372c66d58d66ac0d72e471b35a6a35a6cd3641ccda6d00d5a9ad35a1cb93968d99b31b336603671b1b38e1b8e370d9c70763b0ec70d6cd8761d8e06cd69ad0d69ad1cb939680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ce39c3671ac6ccd8396763a3a740da6acd69ad0359b38d9c1e5c8736ad40e71c9b3636706e9c721cd9ad35a06b963a36d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6d9ab50e3b870db35a6b41c76c30dab968d9a73341c79b0e1b5a6b47334e66838db3561c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6f9720de0dba1e0e7789b907b07378e393c71e20dd680f31d1d3a1ae9d1d386b5b1d83cc3d38741e97483b363835cb3b163a1d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b568d738e70370ec761c36b46e5c86e1d38e0d69ad1cce4e5c86b8d635c6c399b1cce1b3636701b66b4d681ab535a6a3671c9b38e371c0db606b4d4e5a72d0d71c6e386cd8d9c35b1c0dad5a8366c72ce5c86db00e66d8e1adb1d06b6c635ce073a39c3a6b61d3b0335a6b46b4d687388e59d8e3b11c6b4d4d69ad0d66c6b36359b00d9ce8f066b4d68d69ad0e586e58cd59ab51acd96c8035a6b472e4e5a1b339366723666e31b337180
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ab4d69ad35a1e2f1e06c359b1b35a6b0de3c0d835a6b935c8d9cc6ce60eb1d61d63ac0dba7406b4d726b46b98d730758ec3ac7581b603ad1d6875a3ad035a6b46b98d721d63ac3ac7580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a397272e43666cc6cce61b33718d99b8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b9c7383366b4e86e703b19b636cd80ec66e98f21ccdb1d603a761d3a1d6c3ad819ad35a3a743a744763a3a70d731ad86b98d6c0dd3a3a740d69ad1cb4e5a1acd359a3666cc6ccd98074e8e9d0eb61d6c0cd69ad1d3a1d388e9c726b63b0ec7607961ad35a3969cb43669ac6ccd98d66cc00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b35a6b4399c9acd8d66c0dc36c6b671cc1b0d9ad35a1cb3671b381b86d8dcce4360e5a72d1cce6399c86ce399c3671b38374e866c6cd5a8db360d86e9d0cd8dab4761b01b66b4d681ad35a3969cb43666b1b3361b63b0e399c3b1c71b380db56a072d35a399c9cce43671b386ce35c1b9c33636c71b0f266c7638d80db35a6b40d69ad1cb4e5a1acd8d9c399c6ce1b38d9c06db00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4d69ad1ad35a1e3c3ac7581b0d5a6ad4d69ad0f1e1d8ec0d835a6b935c8d9cc6ce60eb1d61ec0dbd01ad35c9ae46ce636730758eb0eb1d606dd3a00eb475a1d68eb40d69ad1ae635cc1d63ac3ac7580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b38d9c3671b38399b1b638e1cce3b1c703d1e875b0eb603566b4d6874e8e9d03666c6cd8738e3670e671b381d38e9c35cc6b61ae63b01b56a35a6b472d39680d9c6b86b8dc1b38e670d9c73381ce8e743ad87b01b35a6b435a6b474e81b38d9c3671b386ce36703972763b0ec740db1ad35a3969ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x735a6b472e4e5c838dad3535a6b41c39ad35a397272e41c6d5a9ad35a0e0d9b51cce6399cc371c6db0c6e38db6181b6c1b399c9cce478ce63c67303c1ad5a8e6731cce61b8e36d86371c6da3036d8371cce4e5c8f19cc78ce60780
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d335a6b5ce39c186d36e71c8c1ad399b4db0e9d8367361b4d6c0f45f00d69b3a761d3b06b4d6c369ad81bd1e801bd1e80e67cb18f30f4c760d9e3c3b1c39db06f06dd83703a5d2798f4c3a7601ae71c9e38f1e06e9d1d3806cf1c7386dc370db1d81ae9d1d3a035cb3c71e383d2c03674e8e9d00d9d3d30ec79835a6b9c7386d36c3a6d81f441ad35ce393a761d3b0380fa3d01aec7474e86b972763b0ec707a71d20db963a0d6bb1c723b07981ba747480
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ae59d3b0e9d063e9c7230ee9d1d3831ec60
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ce6c738e70db1e1b63b00e739678e3c700d9b36c8e5c9d8ec3b1e01ad9b9c738036ce5ce06cd8e6e5d8f01ceb681b39bc780e6dad01cdec3e03b1b6c9cb90371aec761d8ec07c36cb670d9c7336001f0d9bc3c3786e0dd87873b360f6006cdce390e5c9cb9c1b39f1e035bb035ce1b70359b3b1d8763b01e8e6ce39c399b1ccd8078cd9b1e3c3b1d80e66ce71c9b36366c003d1b8de1e1d8f0736b4e5b20e760e6d9cb906f000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a6b46b935c8758ecc3ac7581b835a6b4d68d726b90ecc7661d63ac0d835a6ce636730ecc7660f584e686b4d9cc6b987663b30758eb09cd03ad1d684
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d68eb42
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d69b9c3e0f14d9ce1b39c1b370d9ce075a3ad086b4e7873c1ce39c1a6ce9c35a6d360d9cd86d366c0eb475a1e8f401d99dc3b83c760c3e3c333cd879b0770ed8181d68f426b4d69ad1ae635cc1d63ac26d0d69ad35a35cc6b983ac758758eb036e9d00f98f30ec760ce61f31e61d98ecc19cc0eb475a10
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ad35a6f84f1ce1f0763b421ad3678f09cf0d9b83c73703b475a10766cc3b3c787c181eb426b4d69ad1d8ec1d63ac26d0d69ad35a3b1ae60eb1d61374a0f63b0f1d833987b1e61d8ec19cc0f5a10
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d9e3c3b1d831b399c9b36366c1ce33a761ce806bc5d8f063672cd9c73835ce8e7006b4e59cb9c1f11cce70e673839c738738e703ad876c1d6a3ad4035ec29ae71ce0cd99ce1acdc1ce39c3671b381db0ed83ad875b001f30f43ad1d681b38e6b4d68d731ae41c3671cd69ad1ae4d720e0d69b35a6b43cc798758eb03706ad366b4d68798f30ecc76606e03d8ec3d60cd987b1e1d63ac19b3075a3ad00
  decide +kernel
