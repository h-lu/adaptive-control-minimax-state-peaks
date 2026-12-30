module

public import PeakReview.Proofs.BoxHigh.Part191

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7916 leaves, numbered 1487893 through 1495808 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e71b83c786cd399b903c71b34d9b906cdc8f61d3d03ca83e3873376781e78399d41be383cc6b9b1cdc006b79c1e70d741f30e9e6c7370039bb3c0737c60733a8d736135cd85d48f3639b81cd8de0d5cf13941b8f0d5ce4d43669bd0e6a1c00ee4e51669dc358e7623a79a736079a6e0f1e1d980ee68b4d43cd1669b8f0ecd0d5b3721356cdc85e5484ec5678e3ac356cd84d5cd85d485ea9520
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x79b1cdf00de1e1b34f1b26ae40f1e1b34f1a6e9073372375c1de0e6740f4a83bd0f078e3b19d8dc46ed0ece1ce380733766c1e66e0f1e1d41be3c0f8e1ccd69b3600de70798ed39a07a379b1b806cf0e39356b45a399b5a1ab689cd8e6c38da900ed39459a78d939c6723ce1b31ada35b443ad0d672cd13b459a734dc38d9356cd17217520
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8de6c6f8039be3c0399ab6686cd3c730e1cd39b0e3b939446b7878d1e8e75cc039bae07379c06ae4e94ec6e26cf0e39039bb81bd06e9394eb7073c3a8738ea373441dc399c3671e688f31da7341e69cd839c6e1d680eb5a2d3500
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrl pass_llllrrrrrrllrrrlrllrlllrrlrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrlllrrlrll pass_llllrrrrrrllrrrlrllrlllrrlrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6ad9a2e4d4de1e3647ce0f31dcd01b5e17527286e2e93535ab9a1cd39b0c734dc2ea431ab353b9a1ccdc26cf0ba90bd4ac42fb3158a93eb158a94
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrlllrrlrl pass_llllrrrrrrllrrrlrllrlllrrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrlllrrll pass_llllrrrrrrllrrrlrllrlllrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7aa54a
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7d4ab6729cd36871b526da59ca2c2ea4ea5152
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd366d0bca93a94f473873c1aad9a6b078d64d68ec6b1b343aa1b4d3668cd5b242f2ada669a8ba4d44
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd366f10be2a4f8a94de781e78367507cc3cc79b1cd80798ab71e1d46ad9b909ab66d0bca90733a8d736135cd85d48ecd8f61d381cd8e7b0355b3941cd8de83573c4e50da6a798f0f46b88703e54a86ba35cd84d7385d48f3639b06e3c356d35078cd5b23669cd1c0f54a8ea55b34e71cd0e36cb4d44db25842
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x79a7360dc787727283c78769a86cd366e423bd83c1e38ee1c73b11d3cd39b03cd39c1e3c3a80733b19b91bcd3703ac6b0379c1e63d07a39e69c0762af19d46ad9b09ab4b40355b9394eb61ce31ce33cd10bd9a2a4f92a50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrrlrllrlllrrrllrrrlrl pass_llllrrrrrrllrrrlrllrlllrrrllrrrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrlllrrrllrrrll pass_llllrrrrrrllrrrlrllrlllrrrllrrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cabd1b989b62d0baa4ea94
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrlllrrrllrrrl pass_llllrrrrrrllrrrlrllrlllrrrllrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrlllrrrllrrl pass_llllrrrrrrllrrrlrllrlllrrrllrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrlllrrrllrl pass_llllrrrrrrllrrrlrllrlllrrrllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrlllrrrlll pass_llllrrrrrrllrrrlrllrlllrrrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x72a
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrlllrrrll pass_llllrrrrrrllrrrlrllrlllrrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x756d35169a8ab9b1b46e3686d646b4d3669a26d4b46e368e71cd0d65ac8d9a6c6ccd3586d4356a66c1d51d52ad65ac99b526a26ab592d0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1bbc0ec6cd83c6dc73606dc8f1b86ad40e719ab64c6b4734e6c36365b2635a0dc734d9a1cd8f1b0d5b21cb933661e39b8399a734d8371b4738d686b2d64365b499ab5307334d36669a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6f0e6f03cc6b761cd878dc06e6c7360dc786cb641e78371e39c3761ce60371e36371b07363c738369a6b4d00e79e1e079e0de1b8da371cd01e36dc39bb00dcf0e6e078f839b1b3476368e66c01e370de0d66c9ad1cd98d683cb1ccd86b361d36b439cc1aad9a6839a6c73361ad46b2d6930e6ec1e39d81e36635a39b1ad31b341dc39ae4399b4c3cc6cd86ccd60e669b1b334d60736358d9b31ad0d5a8d69a6b4d180
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrlllrrrrlllrll pass_llllrrrrrrllrrrlrllrlllrrrrlllrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cdf1e039e83ae68734dc38734dc38db34479b1bc0dc786e4d4e9b1cd03c66d34d9a1b8da3c6c3ac80f8f0738d9a6cdc81ccd9a6cda0e6c73707541e635bcc3a7a0f1bb00f8dc39e073c3c39c9ad1cd8da01da68b34e71ce46ec39b07659a1e2b35d46b9a272d09ab39a68baa40f8c6b669cd0768e5986f38e0ec6b81b64ab9699b526b41cd8e70ea356d344da968f19b2d91b3639b0d6a1ad33983aa0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrlllrrrrlllrl pass_llllrrrrrrllrrrlrllrlllrrrrlllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrlllrrrrllll pass_llllrrrrrrllrrrlrllrlllrrrrlllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6f43d1bc237c781e635ab9035734e70ba93943785d49d4a73356cd839b1e361d50e69cc71ab6484d9726a736635a17548f46f2c1b8e6e7301e3356c8d9a73470da668e72d91cd8e6c3686b4cd07c6c73839e1e1b4d39a683c66d46cb930de39b078de0d9b1cd3581e3c356a3666cd18356c9696cb64cda935a0736635a36c6cc6b4355ac8d9a69b334d1c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e637cc3cc75cd03c6f38f003e8dc39e073d0f0eb91b38e1b3347635b439cc03c739ba1e377801cde1cdd80f1cde0736b4366cc3bc1b396c87335a600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrlllrrrrllrl pass_llllrrrrrrllrrrlrllrlllrrrrllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlll pass_llllrrrrrrllrrrlrllrlllrrrrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ed4b3454
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d36f8c3a70e6e03cd8f078ce69ac738d80df1e07c78371b3636680e9e87346ec39c1aad69a1cb2e4d4d66b1ad0c6b2da68cea47370db0d9a6c6cd0e69ac6cd86cb50d9a6cd1c6cb3039bb0786b5635a4d6668e9ac6b341d98e66c35a6cc3a71cd8395a6b36074e39a371cc3596b34359a6b1acd87506ce66c6cd8371b1cd86b3636439b1cd1b3351b34d4d81d668acd9a6a71b26cb40d9b2d91b34e68d86b4cd873c365b239b1cc6b0d6a67306ab669a1b2d93364d68d599ac6b43aa0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x75cd8371e1d43c78751ab6688ef0f078ce669bd0f1b206b669b8d83e1cc73706d69a036af1b26ac2ea4ea50d5b345c9ca6f0f1a8f474eb9035b8ba4e94357274a76d0d9c4d9c71d4863749a9e36635a19e59a21356cd1726a7363c36a365b344d9685ea548
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrlllrrrrlrlllllrl pass_llllrrrrrrllrrrlrllrlllrrrrlrlllllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlrllllll pass_llllrrrrrrllrrrlrllrlllrrrrlrlllllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x72ad9e176689d928b9394e66cd36686cda3c6c3aa1cb4cd6a46e6c738371e1b2da439c71ab64c1ada969a86ab9a6c2ea93539a6c6cd86b51acb64c733426b4d35a68ba90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b37c1f0e646f8e0f275cd803d1badc0737c60738ba4e94d6ae6c1cd8e6e0ea1cd8dc3a8d5ccd840e6ec1cf06ae9353ad1ae31b341d783c6750d66ad23a6d97341e3660dab52d350378ddc7039bb8073c3e0f370de06e38e6c9ad1ce3681cb65b30d9b1cd86ad41e70db8e639b039cd39a1b8e6c356c8078de0e9b87361d8e6d0e66c0de61d8e61cf8f036d1ce381acce635a35c99b531ad00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrlllrrrrlrllllrl pass_llllrrrrrrllrrrlrllrlllrrrrlrllllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrlllrrrrlrlllll pass_llllrrrrrrllrrrlrllrlllrrrrlrllllr

theorem pass_llllrrrrrrllrrrlrllrlllrrrrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x72ae69cd867275a28ba4e539c6e1b5a1ad36689b36366e438da91e3c366a6cd8366c6ce686c371d8d47b0e9e06b3966872b4d9b2c306ae56872b4dad1672c272adc59cb0b93aa535c6c9acb474d9359a1b51ab5689ab35359b0e36a433ad10
  decide +kernel
