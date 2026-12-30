module

public import PeakReview.Proofs.BoxHigh.Part151

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7928 leaves, numbered 1177690 through 1185617 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3c38dad135a6cd85c8f1f606ad686cd366c278cdc8ec673438d5aad4438d5cad1372b459ca6acd4d69b0b6a4d5a961723e1f06d358d9a6c1d339a399b0da8738da366c35a6a359b1b261e3c359a6a366c6cd1ab0d9a6a69acc1ab566a1ab4d668b4d9636599a9ad09b34d4d364d668d669ac36a3569acd10e356d4ad44
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b95a2ce537167529e3c336a4d69b345c85d49ab6b459ca2c2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x78f835a6d3658366c733c6e21c36768e711ceda0ed39b078f0e06e5686cae539e1726ad68b08fc1f701e37139b85c8ead9a1cd8e6c273639b0da8d69b351078f0eb6873c23b1da7341e6c73683c7c1b50356d4ad41e3cd39b03cd8f1cc1f83e0d5b3503b879cd1e3681f1cd1cd83e1e1ad3636680d5ad459d4a6d358e69ac336a4d5a6a5c83c78751ab6689b36399b42da91f0f0d5a6b360d9b1ccd870e66c6cd86c6ad3521d40d5cad0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrrrll pass_llllrrrrrrllrrllrrrlrllrrlrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f0f83ec3b1d60f61d381f0fa0f2c73346ccd61cd636681f0f83a6cc6b34734d60e747358738da1b34d8d6681f1cc7360f878734d636683c786cd8d91b363668d580de73a1e39c07c73878e60f1f074d63668e69ac073e398e6c0f3639b078f0d9a6a073ac3b1b30f1c7360d599b1ad1ad360e669b31acd1acd3586b36364359b1ac6b361b34d46b34d93439c6d1b361b34d46b36364d1b2cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c73ec3b1e69a0f61d8e8078e7d1d3878e600f1f07e1e3cd8e6c07b0ee1e69a03e1f079b1cd83c786ad683c786cd3646cd8d9a383cd8e478e3561e334d5980f87e079b1cd0f1e1b2d0f1c6ac6cb343ac6cd1b33581cf3639a0f34d1e38d5839d61d3660d9a6a69ab26b346b34d603f30ec743d1ce07d83e0ec6cc6b361cd8d681f0f839ac6b46d360e9c73473361acd8d900
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrrrrll pass_llllrrrrrrllrrllrrrlrllrrlrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6f370e6c0f3639b078f0e69b1b340de6c7341e6c723c71ab03673473361b51ab4d6689acd8d938d91b36364d58d598d99a0e786d358da6c1ce68d9b0da8736366c359a8d669b261e3c3669a8d9b1b26c3669a9a6b072b4d59a83c786cd3646cd8d9a3561b34d4d35661ccd3566359a1ab4d635a6c1b2cd353668d669ac36a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f3c0f8f07356b40df1b607787370371b3539a6b4036d16729b34d9b42ea4d5ab35160dc6b689cd39b0b91b356cd439a73684e731e39a1b51ad359a8870d9b34da6b073639d30e1f0ec63d1ce0d5ab4366a734d611b8e69b34734d60f1cd878da1ab4d9a0f1b46cd86b34d46b363668d81ab6a56a1ab5a2ce94da6b1acd866d49ab2d08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrllll pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1bfc780dfc3e003bfb07c039be3c01b8f8fa06d9a6cd81bc66d1ce39a0f1cc78e706ad6681f87839ccda399b0367336366878d8e6c3669a80379be3701cde69c8079bb639a0737580f1e1dc7360dc6cd350dc6cb1cd34d0f2c73346ccd600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlll pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c73e398e6c078f1e6c7203c7c1f1ce1e3983e1f06d358da6c0f878734d63668738da366c35a6a0f3639b078f0d9a6a1e38d58d9a6a680f1f07c6c7360f1e1b363643c786ccd46cd364d0f34d1e3361ccd3581bcd8e6c0f3639a1e3c365839e69a1d63668399b1b346ac6ccd4d1ab33586accd636680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e6f3639b01cdf1cc78e7003c78769cd8371c39e1b5a1b4d9b08f3639cc1e3c356b5078f0d9b29cd4d68366d91b8e687500f1e1e6c739e03c786ce53726cb03c7878d939968e9b26b341bc3b1b23747358356ad03e39c3c73078f83a6a6cd1cd3581e3c39a6b1b360dc73473361acd3501be3f00fd83781b3c69ad1d34d9a0379b8736079b87360e78734d6366c039b91b3c6c871ab95a272cd4d969ac2e46e39b0dc6d0d66cd0d5a6b1acd84d69b1b346c6ac80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrll pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrll pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x79bcdda0e6f34e6c00737c73ce63c7301e39f1cc736000f1e1e6c73780e786b53726e2c0e787364dc5c8eb6873c278f0e356b441f0ee1a377079b836703572b40f375cd03c73cd8e730078f0f46e273c2da91da7343c7870f1f06d686b4d9b081e3c3cd8e6c1e3c36a1e3e0d69b350d9b1ccda1879cc78d83e1e1ad366c0f1e1b4d8d9a1ccd8d9b0d80de6c736079b1cd839e1ad366a06f363c6c0f3639b078f0d9b1b301ad3668b4da96366d1ccd871b5a26cd352e400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrl pass_llllrrrrrrllrrllrrrlrllrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrl pass_llllrrrrrrllrrllrrrlrllrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrll pass_llllrrrrrrllrrllrrrlrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f878374d8d9a39a6b03734d6366c1e398e6c359a6a0f8dc1b669a86d9639a69a0d669ac6b361b2c6b34d4d1b2ccd61b2ccd63583d1ce1e361ad363668734d6366c36586d363668d58d9661cd8e68d58d96635666c1ab334d68d69a0e6c7346cb1b34d4d1ab3351accd4d1ad29ab336358d64d50f2c6cd1ab51b49aca6b334d4a4d65a954d669a9a6acc6b346b34d61aad46ad358d6689acd2b551acaa93595554
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cab55a952
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd358d668d58d9a6a68d599ac35666b1ac355a8d669ac6b24d655aa8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ad4b4d4d599a6b0baa4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d5a2ce5359a6c9726ac2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7336366c3658d9a6a68d599ac36599ac6cd0d9a6b1acd0d666c6b46b4d86ad43669ac6b346ac6cd3530
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1d8f8d8e6c0f3639a1e3c3669a83b879a68758e66839a6b1b3471ab526acb46accd4d9a0f1e1b34d91ccd8d9a386cd8d934d591e33635663666c1ab5683c71ab1b335346accd61b3358d9a1acd359a1acd358d69b0ea0ec74735874e39a1b34d6359a1b33635a35a6c3669a86cd358d668d58d9a6a683956acb350d5a966a9acd3585d49ab4d92c6b36364d8d593666870d69b1acd1b1b2d49ad1ab3358d687546aad69b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrlrrl pass_llllrrrrrrllrrllrrrlrllrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrll pass_llllrrrrrrllrrllrrrlrllrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d4ad3a95a6b4d9b0b9372b4585c9b95a2c2e4dcad163c66d1d339a1c6ad5a26acd4d668ba91ccd8d9b0d58d669a936599a871ab656a26acb353669ac2ea46cb34d63668d669ac3569a8d69b1b344d669a9a6ac871ab656a26b4d4b354d669ac2ea42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab72b454
  decide +kernel
