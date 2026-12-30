module

public import PeakReview.Proofs.BoxHigh.Part021

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7647 leaves, numbered 171043 through 178689 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1bc8e79b1e039ba0f19d35a39b0dc7341ce8e6c3c6c359b1ad1b34d81e3639c3669b1b360d9a6c6cd86cd3506e6c6e0e71c6cd8d90e5b3346ccd36035ba39c39b078dc39c359b1b34734d81b8ce69b1b360e69b1b361b34d41f18e5b363983734d1cccd81acd8d9a3669b0d66c6cd0d66c6cd1b43669a9ab1ab30d9b1b31ab1ab361b34d603e31ad9b1cd06e69a3999ab06eb0e9ad06cd8d9a365a365a6c35666c359a6b1acd81b36398d968d969b0d59a6b0d9a6b1acd83666c6b46cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x73d0f0ec6b31b3474db439b03cc6b65c86e35986ecc3a6b06d4cd358e599b31ad0371b478d86b2d646cd34e69ac36a0d6e8e70e781e370dc359ac6cd1cd3581b8cda69b360e6c6c6cd86cb640d56cd3617549a9b334d639a6b0d5b23596cd1c3699a0d9a7386d46cb64c733473358d668d99b06ad69a1b2d35359a6b0e1acb5933a91d358d9a39a6c3669b1b343669b1b346cb50d669b31b1ab306d5a9726a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x72adad166cb0b93ca94d669b3471b26accd1ab36366359a1ab5686b4d668c6acd6359b0ea36b10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x73743c37363c1ce38d9b1b341cb669c8d9a726ac1d36b0eb1b340f8c6b66c7341b9a68e666ac1bac3a6b41b363668da8da935666a359b1b31acd80dd9874d6878dc1cccd8d9a359b0d66c6cd073363668d66c39b1b34359a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1af46e1cf039ba1b86cd58e69ac0dc6734d6366c1ce39a366c355b340f8c6b66c73606e6c6c39c71ab03659a9cd35871d49d92c734d8d9b0d69a8d69a9c35671b20e726ac734d86d686ad689acd3668e3691b3639c3669a8d9a6a6c3566c6cc1ab966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6f8e0f31ccd9cd1cd80f473cf0f00dc786b4d9a1ad366c386cda3674d0d6b4359ab461ccd9b1b39839b1cd86ad6839b87386b35366c1b358d9b0da0399b34e6c1cd8e6c36873639b835a6cd0d69b358706e6c73839b1b86b4d9a83719b4d6366c1ccd8d9b0dad01b2ce58d66b46726d62c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6f30e9b9b1b80e6e83719cd35a366c1cce68d9b0d66b41b3639c3666a3669a9b06e6c6c39c71ab0e66c6cd035b39a39b078d8e70d5a6cd0738e3669b23669b26ac1dc6399ab0d6b1acd06b4d9a38e4d963566c6c9acd03e31ccd9686d6359873b0e9ac1b2d336635a3666c6cd06ccd363668d66c3666c6cd0d59acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x79c366cd39b035cd39b073639e0ecd03a79bc1bc079e1c3c674d4e68dc7340356cd17274a73639ba0d56cd60d9a9b4d5870da6a738da1d46d668839b1cd875a1ab6689abc6a6e42ea46e3c366b1ccd8366c6ce686d4371cd1e361acd66c1acd359b0e076966a0e6c7876686ad9b09ab92e46b66c7360f1b1ce1aad983971c6ad93076a5a6a1d52ad9a6c6cd8751ab5272d08
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x771e0f1c74f363703bc37078f0da6c6cf1c80df1c1e4d6e398e6c00d6ee383a6b669cc0f1be301ba39e71e039e83c66cd8dc7306f0e68f1b8356ad35078d8dc356c8da69cd347079b1e0dc6734d8d9b035b2e61b36398d5803a6f1be3073c079c70f19d373343ac6cd0dd1ce00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d378df1839c0ee31e33a6e6c6c1d98e66ac1ba39d00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e7a1e0dc6798d7a3a79b1b80e6f8c037379837073d0f0f3c3c1b8ce69b46cd81adc7347360f1b1ce1acd8d9a074dcd8dc0ee31ccd5803771874d6e8e7439e0035bb8c3a6b7473873c03c6f8c06e8e79e1c0e7a0f19d37363c0ec73356837473b01be30e9b99a0f1ba0e71c6cd3646cd364d586cb4e3661ad6359a3666c078dc370d9b31ad1cd639a0eb1b346b361ce39a1ad34d9a6c079e1e0dc674d63668d9b035b8d8e6c1b8d8e70d66c6cc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7c63973cf0e0f31adc73473603d1be300de8de60e781cdd0f0dcd8f0738e366c6cd072d5a36669c1d36b0ec6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce38f8c72e71b1e3606e5c8e69e1b5073ce383cc6b65c80e9bc6e1ce0771c3c6734d366c06f239e71e01b8e639b835a69b34d8359a6b1cd635a1d64365b266d48f19cd36371b41ce39a3c6e0d65ad341cd39c368d96c980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b761d3cdd0f01cdd039be3073c1ae6ebc073740e6f306e1d6e0f1e1d43c71d46ae688f8c73366d1e3701ae6c73839b1b86ae69b0039e1c76399d4359b239e5c1e3581d3734e703ac7338379874dac0d5cd1749a9b8cda8d96cc6399a03e31cce79e1e07c635b3639b01e8dd9806bd1bc1cf039ba1e1b968e671b4366730e9ad8735800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e37c60e70
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1f30d6e135e17523b8e1e3356cda06b573439b1ce1d40ed9a2d350ea55b363c6e0ea8d5b9351356d3174863956b33935a19d523a6e6c6e0798e66cb906e8e799c06e3639c36c8d669cd3618da99a3c66ccd9a1b8d8e6c356c872d336a6073c38e69ac738da0e9ac7346ec39b06ab669b03669cd86d46cb64c35e3639e07370f0d9a6b1cd8da078cd96c8d9a7361b40ea9669ad3369a38d5b24d681ae3598d9a3b1ae1b343596b4d0e669ac6b4cd8d61d40db65a6a2d350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7337878d91e8e7580f474f60737981b2e4e53ae70733c3a86ce369039b86e1ab4d4e6b1ad078d935a3a6d87360dad340f3d0f06e33e31ad9a73606da397186ee30e9ada01adc73478d837473873c1ccd358e731ac0357333a4e585d27529e58d99d0d668e9b5a1cd98355b334d60d5b25d26a7338d8d5b263668750d666b4d1c6d920
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6af1a6b0ba93aa5376c1d8d986e8e781d2ad9c6d26b41b38cea4e535b2e61cd8dc3a86cce43aa1b34d39b1ac3a8d6b4d10ea36b56cc5d49a8b93944
  decide +kernel
