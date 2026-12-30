module

public import PeakReview.Proofs.BoxSmall.Part056

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7571 leaves, numbered 442389 through 449959 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x74b3a58d68d9ad1b686ce1b4dc3c1b4d68db3560d6e0e66da1d81b33566cb1cb3960ecd835b4da1d0d99b2e4e71c8e59cb0769a1d69b0e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d6c3a760e6b61d3a0d36731b3986cd98d66cc1d63b08ec71c9d8ba474b361ccd3968d99cc6ccd8366731ace1ad35c35a700e9d1ce1e8c66ce6366c366cc6cd60f146b4d8d5a9cce3646cb93a71c80f47a1e899d9c3b383ad1d60c798b3a58d3671b386ce361acd8d9c366c6e06b4d6c3a783a761ce806aeb1d8758f063599b38e3935b1c73839c6680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6b4d68e5c9cb43671b386ce39c1b38db1c3671b380dab35a6b40d59ab1cce39371c721b6ad40d5a9cb4d46ce3639c70d71e1ace06d9ad35a06b4d9cb0db560399cc733986ce398d9c7306cd8d9b0d6c6b60d69b3361ad8d6c06d8d726b91b398e67301ab53671b235b1c789d8e3c439ad35a399c9cb407336364d9c6c733835b1e1d3874ec39c0e9ad35a36731b3980d9b1cb361cd59ab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b339c71e386dc3c3b1c1d63a3a4e97483cb3635835cb39636687660d99b68f0ec4ec71d88e966875a6c1e59ac6a3a0eb1d1d274e8e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x763a3b13ad361d1d23a59d2c36b61c6ce1b638e706d3566cb0f0db1c39b471b381ae5c8cdb1b360e67360da66d3586b60e5c9cb19ab535a6a3a586ccd69ad06b3366c63b8035a69cce3939c71c8ec71c9d8ba40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8b93b163668dc71cc6ccd86d8e3670d9c6c1d339b435b0d9b8760d69b1ad8d6c1d86b66c3b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d9a6b4d6838db3561c36b35a6a1c6da3836c7339399a366731b33981b873566cb64386d8e669a9ccd8d9c0f0e6b61c0e71ce1ae370dc781f186d5a8d69b1ad35a06ce71c8e8e6cd69a81cb371c73838db1b335a6b40db19cd9b01b36366c35b1b3835b1ccd86b635b03d1e87a235a6b46b935c874e8eb1d60371c727638e4762ce961ab535a6b43969a9b3363666c035a786b4e1b4ec39c1e2c6b4d68d69ad0e9d1d8ec072cd8d63566ac6acd9600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1bb1d0f30dcc760e66ce3939c71b8e0ec71d2763a3b106b5b1ad06b9672c72ce583b303a7474e86b966c63b30eb310
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad35a6b46b935a1d98ecc3ac7581b0f4569ad35a35a6b43b31d98758eb0360d69ae635cc366cc6cd983ac7584e686b4d731ae46cd98d9cc1d63ac26d03ad1d684
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d68eb42
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a738cd335a6cd86b6366c1ad366c35a6b607a3d0f441ad3599ad35b0e783a6b61ce0d06cd5d6c39ad83b61e830e9ae747a1e8981e8f426b4d69ad1ae635cc1d63ac3ac7581b74e80d69ad35a35c9ae43ac761d8f036e9d00d9e636730ecc7660ce61ad36731b361d98eb067303ad1d68435a6b4d738e4f18c3a75983a6b547a0cd69ad35a35a6b43b1e1e236e906b4d59b1a6d81ad366c761d8f06730d69e2ccd81d68f420
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7d0af58535cc6e986d8f306bc787898d9ce393671c8d60d6cc7672c607a3d0f446ce36cd35a6b41c369c6d66c383666c6b56a35b1ad8763b0361ccd8dab1b3c46c0ef1e0ce61d99cc1f1574a8eb500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad35bc7831ad738e7079c7806be3c18db9723a06bb1d853cb919b370d9b0d9c6ce1b38d9c0e761ce875b0f4036763c2c74cd9c7386b8e70d67073a39c3d1e801e8f43ad1e81b38e6b4d68d726b9070d9c7359b1ad35a0e0d5a6cd69ad0d731ae61d98ecc0dc1acd8d9ad35a1ae635b0eb1d606e03e3c3b1d833661f1e1d8f0673075a3e3c2ba74500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d68e5a72d0d726b91acd98d66cc0d8d9ab51ab53669b21b0d69a9ad35a1ad35366c6cd81b1ad8d6c360d99cc6cce46ccd98d99b306b366366b0eb61d681cdd3a072d353666c6ce0d99c6c9b38e371c0e6d581b334d99a3666cc6b360d9ac73875a3c0e6e9d03566cb1cb3961b6c03b1d8763c19cc6cb9359c7239c668db1b3a6078b3398d9cb1a9b4d6078f0ae9d14d69c7274e391a6b4d4d69ad0e9d1d88356a72cd33566ac680d69ad1cb939686cce636672359b31acd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7a7474e866c3674d68e9d0cd83d8ec3d60cd87b1d1d63b066c0ce9ad1d3a18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a399c9cb90d99b31b33661acd98d66cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x758eb0eb1d60ce63666cc6ccd98733639b1c3671b381acd9b0d66b60d9ad874d681b56a35a6b46b4d680eb1d61d63ac19cc6ccd8d99b0d9c6ce1ae3839ad1ce1ce8e7036c74e8d69ad00d69acd8da69b0d9b1b360d69ad33986b63666c0eb61e87a3d035a6b46b935c874e8eb1d601ad35b1ad86b4f06b4d6c3a7607a3c31ad35a35c9ad0e9d1d8ec00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad35a397272e4366cc733986b366359b30370d5a9ad35a1cb93968d99b31b336606e0d69ad1cb9396872e4e5c8d66cc6b36606e1ab35a6b43969cb46ccd98d99a0d83666cc6ccd986ccdc63666e30766366cc3b3361d99b01b6374e81cce4e5c8dc66cc6e33660e6d871b631b638d986cd69a8e99d236369ad870d6ac6c6c6cd8e039b35a6a06ccd98d99b30d99b8c6ccdc60d66cc6b3661d9b0ecd80da6e9d0397272d1b8cd98d99b306d8e3663666c3699b1b386cd8d701cdab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e9d1d3a19b0f4e8e9d0cd83d63ac2b47ac75859b033a7474f218
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b39c70d99b8e0d66e9d0e9d1d3a0d86b36c6e9d06c0eb475a1d68eb40d9ad35a1d3a3a740dd19b8c6e33661b6356a6b4d6838e6cd5870db1ab35a6a1c7368e06d9a3363a66c3b19b1ccd835a6b4758d6c1a6c6acd58d9cb90dc1d33b18cd8d69b46e01b5635a6b46b4d680
  decide +kernel
