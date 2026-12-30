module

public import PeakReview.Proofs.BoxHigh.Part019

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7646 leaves, numbered 155425 through 163070 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7952b35ad169b4b1cb3535b19a6d4b0d8da4d69cb351c721d46b5a26ab5ad169cb0b90c
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6dad5a2e4e5169a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad9a2e4e94d9cd1cd86ad5a1ad3668e1b394f1b26b343a8dad10ea372cd136d668b4d45a39bc1b86ce58e69ad06cd58e99cd0dac1d3639a371b0d5a6b360d669acd86c1ad9b1cd8371b1ce1ab4d9a0e71e1b34d46cd353581b52ce535a6cd1c726b2d06d68b3658d669b346c6d26b33436b06b363668d5a8d66a70d99a3566c6cc6b360dacd439669acd6183d4a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7a952cd399b1bb0e6b07951ab659a89ab69a2e91e370e70d669ac6cd839a6b1b361ad6839a6c6cd86ad46cb5381ea561cab59ad19c9b2c26ab6669ac2ea90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x73c3c3e3873371e3646e8e701adc731cf03c6e1b86b4d4e6c6b01cf370f03e31ad9b1cd803a6b9bc1cf01e7a1e0dc674d4d9a371b01be30e9b9b1b806f0e9c39b839669ab3583566a734d61c39a9ad1cd8d8759a1ab59a2371c734d6366c1cd36366c35a6cd06cd8e70d9a6a3669a9b00df1874dcb6073741b8cd96c8da69b361d435a6723734d8738e3561b336606b71b1cd8371cc7386b34d9a0e71e1b51b2d9383b8c78cd586b58d668356c9749a9ab3636636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7a3766e039be30399d1b9a26e62d1e69b8371e1ad9a0dc786b6686cd371cd0e03b3706e3c3a86e3c3a8d5b3447c70e66cda3674c0e66cda3d1b81e3639bb039578e4e5806ab669b39c871d627958b03b3c1e38ea1e33a8d5cd11d35cd8e703cb86e3356a06ab669cd871d49cb06ae6c2ea4ea539b1b86ab9a6b06e4d4e6c7343aa1b2d9a38da90ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1d4b34d69b2ce5871c9ab5a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1cdf1c0e6ec0dada1b3631b8f0da36b11dc783c71b50e66b4d9a1ad39b0e03b38738e1ccdad0d6d11e635ada0d734e6c1cd370d81cb34db166cb03e38733669cd81ae6c7360e6c7386b35a074f363703cf0f06e3366c6cd806b4d9b0e39356b4668e6c7361ad686ad68c6cd639a6c368da90734e6c3636935a6cd471c8dc786b4d9a1ad3668e1b36366c36b0d6b44359cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6ee0f3873360f61d3b4d80dc59cb1cce364d6d19c8365a6d2c6b63693671c721b5a0d6cda1b4e638736370ea36b4479c6e0dc786d60f1c6b4d9b06cd39b0d81aada9672c1cb3535ad169b4b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6f8e0f31b35a73603d1d3cd8dc036786c6d26b4d9a38e47335a734369cd1c39b1cd86d61ad688399b61b689cd39b0e3646da738399b86c371e1ab5a1ad3668e06b4e59a835cd8e6c1cd8e70d5ad07378370d5cd3560d9ac6cda1d41de1b8371e1b36366c0f19b3c6c8dc73606ce9a8f1b835a6b358075a2cd4d9a6d361b1b49ad359a33906b35a33936b16366c6ce686d46d626ad366b0e3643ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d8d98d6748e9d6c1d9e0f1c75036b68b4e50e59a6ce38e4dad1618e9669e38ecd0d5cd84d736175219e548
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x771e0f1c74ed0eb8738e0de7079c399ada00f1c6ebc0ee1cce837987635cd39b006f30ec6b6736039bb8f00e71d46da26e68b46b9a7360e6c7386d0e6c6e1ad9a1ad366c3803cc6cf474f34dc0737c7006b9bb8f01cde40e6f306f079c6e0dc786b4d9a0f1c6cd8d9e341b3639cc35ad03e3873366c73606bc731cdc0e6e1ce1b34da6b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ccec35cd84d736175235cd8e6f01cdc370d5e364d5c81bc3c35733720e69b1be0f86c879503d9a2cd0ea55ce4d63a787c35c43ca8d72cd44d5b8ba4e945c863a956cd8df078d43ca8d5b2e93a51356ae93a517219e548
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlll pass_llllrrrrrrllrlrlrrlrlrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1abd2a566b4ce4d68d66b4c6b43aa355b34d84d6a5a17a952754a2aec6cc6cd1d3c39a1ad2d69a1b4cd8d63599b1ac356a1b2d64cd987368d9b0e6c6cd0d9a69acd8359b1ac6b361b2d90d65b266ad4c1cab699a6a1ad2d69a38da935359a6c9b1ab31b343aa1ad2d6933a91cd363668d9a6a3669a9b0d599ac35669ac6b343666c6b1b34d8359a6b1b346cd3586b2d90d69a6b3466ad4c1d5a951ab569a8ab669b1b34746ad49ad09aad692d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x73c366c6cd0e6c7346ccd439a6a6c6acc399ab1ab346cd358356a6731ac6b3635a0d99a9b1b31acd1acd8d9a1ad2d6683669a6cd3471acb64c3669ac6cd1b34d86cd3636686cd363668d9a6a1b34d4d8d598356b2669a9b2d4cd88
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x737839bb03c739cd073637261f1e0dc734d439c6b1cb3039bc781b9b0f1e1b2d41d8dcd0e72c6cd81e36c356c8d99b3470d99a39a69ab1ab346ccd80f1b686cd876366b0d99b06cd34d9a686d336635a3599ac6b43596b20e73b06e39b06d8d9b0d9a6b0da6b1b341d8d9b0d9a6b0e9ac6cd0d9a6b1b346cd3606d358d66c366c6b0d9a69acd0d9a6b1acd86cb5035c99b31ac6cb5336635a1ab591ad34d9a68c73346ccd635a3669b0d65b235a69b346365a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x73639b0d9a6a3669a9ab0d966c6cc3969b1b31acd835669ac6cd1b34d60d59a6b1b346b34d61b34d8d9a0d66c6b1acd86b2d91acd8d93560
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdd0dc3734d1cd3361b34d61d358d9b03b31ccd61ad8d98738e6c1b34d63668d9a6b039d1cd8738e686b36358d66c1acd8d6359b0d669b3036e1cd8736358da6c1b8d8e66c359b1b341cd363668d9a6a3669a9ac0d9a6b1b346cd3586b2d9a1b34d8d9a3a86cb64cd91acd8d98d58d59b0d666b0359a6b1b346cd3586cd3636686cd36366c35a6a1acd8d98d58d59b06b363668d96365a6c35669ac1ab52d3536669b340d9a69b346d46cb531b346acd8d98d6686b4b5a46ccd358d9a6b0ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrlrllr
