module

public import PeakReview.Proofs.BoxHigh.Part043

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7912 leaves, numbered 340394 through 348305 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x73cf03e3c1b8d9b1b39a039bc6e06f1b83c786cd8d9b00dc6e1ab5a1ad3668c6cd8e66d0d8da91cdc39b0d9a9cd360d9b1cd361b50e69b1b346b351ad3530366b4d9b0734e6c3873639b0d5ad0d66cd11cf0d9b46cd839cc6cd86ad68366c6cd86cd351b34d936072b4dac59cb0371b8e68d9b07363c6c359a6cd0736366c359a6c8d9b1b26ac1e3c366c6c8d9b1b31ab0d9a6a6c6b306b4d9a3393658d59a6a6cd06cd3668d8da9356668d9669b31acd0d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrrrrlllllrlrl pass_llllrrrrrrllrlrlrrlrrrrlllllrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrlllllrll pass_llllrrrrrrllrlrlrrlrrrrlllllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ce6c7360f1b61b4d8d9a0dc7361b34d46cd353560d9cd351cd8e4d5872cd358366c6cc6ac6cb31b3346accd63668366c6cd1b2d1b34d4d86acd3586acd358d9a1ab3535a6c0d9669ac6cd1acd3586cd3636686cd36359a356a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7c7839e1b34d9b039e1b368d9cd07398dc734356ad036f0e6e078f0d9cd1ce3581e3c39c6c6d360dc7346cd86b36366035a6cd46726d62c734d639a6b0da8d5ad1359a6c9c720e6c7361b1b526b4d9a8ce46e39a371cd0d69acd0d5a6b361c359b1b346c6b486b5a0f1ce1b8e686b35359b06d358d69b0da1cd363668d5a359a986cd8d9a3669a8d9a6a6c35669ac1cb34d966b06d62ce58d599a6b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrrrrlllllrrll pass_llllrrrrrrllrlrlrrlrrrrlllllrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8f1cf8f01b8f1b6680e6ec1cdd81f1e0dc6cd8d9a0e786cd8d91cd8e4d58378d1e38d961ccd8d66039bb078e741bc70e71b2c399ac6b3436b1b346b3607639cd3439ac6b343b1b346ccd8399a9b1b31acd86b363580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6ce6ec1ce79e00e6e1cdc1d8dcd8e6c0e73639b81e378366a6d3580ee1b39b878e606ce6c7360e6c7361cd363668039b8737607639cdc39b03673639b06e39b0e69b1b340f3c1b39b1b3606e366c6c8e6c7346cb01cde3c0de3c1cf0d9b1b3603c6f1b606dc7343c71b33503787361cd35a39a6c1b39a399b0d5ad07336366c3669a8d9a6a6c1cd8e6c3669a8d9a6c9ab0d9669b300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrrlllllrrrl pass_llllrrrrrrllrlrlrrlrrrrlllllrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrrrrlllllrrl pass_llllrrrrrrllrlrlrrlrrrrlllllrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrlllllrl pass_llllrrrrrrllrlrlrrlrrrrlllllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrllllll pass_llllrrrrrrllrlrlrrlrrrrlllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x72b4dac59cb0e39356b45a3669b35871b26ad68b4734d6366c35a8d5a936599a86d61ab5689b2cd4d669ac38d90da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab568b3658da96729ad3668ce4d961c6d26b359a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ce7386e360e6e1cd8734d6366c0e6c7361b363661b363668d960e786cd8d9a1cd8d9a36668734d4d58d59a0d9a6b1acd86ad46b4d49ab34d46cb34d98d66839b1ac6cd86b4d46b34d9386cb4d8d91b34d4d8d98d66c1cad359ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6f8e0ee1b3d1b878e6039f1e07c78371b8d8d9b00dc786d3563a67341b368d9cd436b41bc3a68dc7343569acd83659a9b34d87078de0e6c6cd1cd360dc7346cd86b34d9a0d9b1b361b34d46b34d93560366cf1a8f1b073639b835a6cd41cdc39b8369ac734d60e69ac734d61b581b8f1cc6e360e6e1cd8734d8d66839b1cd86b363646cd8d98d581ab95a2d3696359b1b346c6d49ab3340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrrrllllrlrrll pass_llllrrrrrrllrlrlrrlrrrrllllrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e38f1a9b46e3b1b20d9e3646f0ec686ae5683770798d707a37581b2ce58e671c9b2c1b2d36963b1b26ccd0da8366ec3a6b83d1b81e8dd839b83659cb1cd4d681cf0e6e0e9a9b34734d60e9ac734738d61ad359a035ad166cb1cb353569ac38d9356b45a0d69ab3946726d68b1ce4d963a6a6cd0da8d6b44d669acd871b21b50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d3cd8e6c0f363781bc3c366a6d3603778781f1e0e66ce72378763500d9b1cd86d1b589ad36728ce473639e0d69b350d69b361c39a6c733c6c86d46ad5a20e6c6e1ab5a1ad3668c6cd8d9b43636a478e3669b360d9b1b3986d43674c78dc1ad396686ad3672c381ad3966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrrllllrlrrrl pass_llllrrrrrrllrlrlrrlrrrrllllrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrrrrllllrlrrl pass_llllrrrrrrllrlrlrrlrrrrllllrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrrrrllllrlrl pass_llllrrrrrrllrlrlrrlrrrrllllrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrllllrll pass_llllrrrrrrllrlrlrrlrrrrllllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1db0d7139c71b48f3873361ad5b4369cc60d672cd0d5a6d2ce5870d6d169b52c738dc368da935a6cd19c86d46b5a23a767341e6c6e0dc786d41bb8f03e387335a6cd01ab68b3658e69ce1c6d26ad68b41b4d8e3936b458f1c6d46ad689b34e6c38d90da878e35a6cd0d69b361c366c7361b51ad688d9b3639cc1cd8e6c36b073639b0d69b360d9a9b4d61c0d5a6d4b39439669ab5a2d36587035a6cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b38b93696399b46d89b4e70e390da8d6b44e59a6b5a2ce5871c8ed39a1ccdc386e3c36a356b44771e0f1c6b5a0e66cd366c1b34e6c381ab4da967286cb35359b345a6d4b0e1b34d9b0e364d5ad168e6c7361ab5686b4d9a26cd639a6b43636a436b0d5cad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b9be381cdd80dc6e1f1e0e66d4366b4e68734e6c383cc6b69cd81b9b1cd839c6e1ad6803c6f0798d73639b0373639b81ce370d69b3503c6e71cdc06db873703c78733639a6cd006ee3c0f8e1ccd9b1b3680e79c1e78367398dc734039b1ce1b51ab5a26cd366c38d91b8f0d69b3583669b361c367346e39a1ab5a1acd66880
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6be61d3ada078dd9e00e6ecf01cf981ae369366c5c8eb61b38c78e368dac40e6f306f079a6e0dc786c3c71ab5a1ad3668c3e3c1ccd66cd06cd9b1cd839b1cd86d407c70e66b5a0d6cd39b0734e6c360e9e69cd81e6c6e0dc786ad680da9672c6b4e6c38e4d6b4580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrrllllrrrrl pass_llllrrrrrrllrlrlrrlrrrrllllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrrllllrrrl pass_llllrrrrrrllrlrlrrlrrrrllllrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrrrrllllrrl pass_llllrrrrrrllrlrlrrlrrrrllllrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrllllrl pass_llllrrrrrrllrlrlrrlrrrrllllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrlllll pass_llllrrrrrrllrlrlrrlrrrrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e783673760dc736c0371e39d8371cd81cde0e6e0ec6cd86cd3586d358d9a0378f073c371cd86e39a078f0dc7361b8d83c7386e361b34d6359a0371cdcd06ec3b1b606ce6c734371cd1b3350da69ab1ab34366b1acd1b33606f1c39e1b34d4399ab1acd0dac6cd1b34d60d9a6a6c6b346b361acd8d606d8d9b0d9a6b0e69ac6cd0d66c6b46cd360d99b1b346cd361acd8d981bb0e9ac39c7343666b1b346cd360d9a6b1b346cd361ad3636683669b1b346cd351b34d4d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e39f1e03c7378f00db8db81e3c3770770d9cd341cf30ec6cd8078f0e798798d9b0736c369ac0de1d8dac1bb0e9ac1b358e59a3666b0d9a6b1b340739bc1cdc0dc7370736c369ac3a6c6cd037873707363668e69ac1ce39a39a6b0d9a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrlllrlll pass_llllrrrrrrllrlrlrrlrrrrlllrllr
