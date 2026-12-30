module

public import PeakReview.Proofs.BoxHigh.Part114

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7874 leaves, numbered 890933 through 898806 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x79e86e0dc78798d6b9a0d6b98734dc383771e0771e0f1c6cd37878d400f1c74eb60eb86cf0e837c707c70e66cd39b006ee3c0f8e1ccd5cd80de61d35cde0e7a00d9e1c75a27668b1ccd9a78e60d9cd1cdf01b5c9ca0f1b1cde06dc9ca1acf86c9b2e90e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrl pass_llllrrrrrrllrlrrrrrllrllllllrlrllrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrllrl pass_llllrrrrrrllrlrrrrrllrllllllrlrllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlll pass_llllrrrrrrllrlrrrrrllrllllllrlrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e6399ad39a0d73639c1cd8dc35ad0379c6e0771e0f1c6cd366c035a73471c9b5a2d1cd8dc36b0dad13669b361b1b20da7361c726b5a3346e3c35ad0d5ad18d9b1cd86d1b521acd5a0dc786cd366c1b34d9b0da1b3c7237876350d672cd0d69cb347073367391e3a60d9cd1cd86b4d6683d1bb0737981ab3658f1b26e33906d3658ec6c9cce390dad01b2ce535a6b3471c9b58b06d2ce58d69b351c726b5a3343ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccdb435b4639a6e1c6d23ccdc1b3c36878e35a6cd0d69cd1c0d5b2ce50d669b4b3961c3b31669cd8e6c3ad0d6b44d5b3585d21c7548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlll pass_llllrrrrrrllrlrrrrrllrllllllrlrlrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x771e0dc71d35b4e703ce3706e3c356b40df1c1e6399b3639b003c71bb8f03e38733678e478e700de61d35cdd839e801bcc3cc6b9b1cde00f46ee3c03c71b36366c1b3639b0da86ce639b835a6b35835a6ce58706b9b1cdc0e6c73c1ad3672c0e6ec1b8734d963b1a9b8e41e393563676364356b400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6bd1bccdc0737980e6ee381cf41ad6c35b1c371e1b51b523e3878cda87335a7360da7361b00e7b06e1dc783c71ab668399ab9a1b34e6c3a83a6b9b1ce079b1b8378786cd4d9b00798e66b4e6c0d73639b0736370d5ad0379c6e0771e0f1c6cd8d9b00d69cd871b26d68b1cd8dc356b4356b470d9b1b361b46d480
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlrll pass_llllrrrrrrllrlrrrrrllrllllllrlrlrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x79be381bd039e86e1dc783c71acd68399b3639b073639b0dac0ec6b9b1cd81e6c6f039c6e1ad366c00dc78798d73639b80d73639bc07363783578e4d60379e86e0771e0f1c74f0ee1b38c3770798e66d001d3cd8dc0ef0dc1b8f0e69b46e3b1b2037c707c70e66ec3a6b839bae0039b1cde06ad9cb06b4d9ac386e4e53a678d90ea36ad11b8f0f1a6b1b3b1b20e67346e3b1b21acd683761e70e6706ec3a76c06cb396399c726d8b06cb39635c726b62d0dac00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ccdd70770e6707a3a79a6e00de61d35ae6c073771c0738e8ec4e9635b4e6c1cd370e1ce3c3a8d5ad103d1bae0737981ace93a53b3c1b8e3a8738ea3573441d6c399e1d0d9c67523e38733669cd81ae69cd839b1cf07580d6ad9a2e93940
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrll pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f30e9e6f8e06f4039be380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrll pass_llllrrrrrrllrlrrrrrllrllllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b8f0ecd0d5b3684d5cd85d48e66cda39bc07a370e6f30355e35c4d9681cd8de83578e4d68372729d35d0f46e21d503d9a2cd43aa55e3a4e53ce1cce86ba35cc43ca8d5ab9b0ba93a5136b62e4e517218
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x798d734e6c0f34dc1ce370db4d03771e07c70e66f0e723d1d3d003573617527529cf0dc357353683c726b1bd83c6e21e950d9a6f0f1a87546b65c9a8839b1cf06adc9ca1b4d3b1b31aba4386ccd9b90cf2a46e38e9ae87a3711bb383cc7336d00dd875c39c706f30e9ad6c06d2cd4e71c6c9ada33903761d8d741cdd9e01e2ccd7986b709ae2ea41cce8db44f3163ccdc1b8f0da878e3b343573610f52a06b56b8b93a51726a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllrllllllrlrrl pass_llllrrrrrrllrlrrrrrllrllllllrlrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrl pass_llllrrrrrrllrlrrrrrllrllllllrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrll pass_llllrrrrrrllrlrrrrrllrllllllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6abc789b8b42ea93aa53cc7335cd06b5cd0e69ce1d074f363703b8dc1b8f0da69bc3c6c8074ad39b1cde076686af1a6b426ae66d0baa41cd39b0e3b344ecd16371e1b9353a7a1e3710738e72379c1e70e676036e2e4e506e39c8de61d8d76036e2e4e50e566cec35cd84d6e17521c0f52a1cd370e8ecd13b345a3c71b34de1cd41b8e723d1d3c0db2e4e506e39a39b836b4d0d669cd935a1c0f54a8d5cad3761adc26b8ba90e3d4a93aa5843ca8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ccd9a78e60d9b473781d66839b1cde076686af1b26cb90c35cddc0e6f301cde60dc3e1b8c6e33a4798d9cd39b035cd39b07363783b3401bd0dc3b87331cce3a474dcd39c0f34f06e38ec80ec6b5cd075b8366e1d06ee3c0f8c733669e3601d2cd39c6e1d9a1ab66d09ab66c2ea900e956ba4e53af0738ea1ccea35cd10ea8dae68b93944dae68b93a51720
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrrllll pass_llllrrrrrrllrlrrrrrllrllllllrrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x752adc5d274a6b5cd839a6e1d4399b8751b6688751b6cd1727289b6cd172728b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e3c369a6f0f1c83a71b91bce0ec6ba077169a0d9b91e8e7a07966872af46d89e2d08d9bcc3a6bcc0e6ee3c01e8dd9e039bcc0d6e687339c31adc33a91e71b8371e1ad366c0f1c6cd3673906cda3c74c3ac01cde7039e83d86bc31af0cea47c70e66cd371cc0e66cd3c6c1cd8e6f03ac03cf078e36cd07335cd0e69cd870798d78d8e6ec0373639e81cde0dc372729d8d743746d880752b366d1cde07561aaf1c9e2c26af1c9cb0ba900
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrrllrll pass_llllrrrrrrllrlrrrrrllrllllllrrllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6f38f03b8f078e3669b8f1a03798798d7a37b039be3800e6c6e1d46ae69a26ad9a2e478e399b46ee0ee1cce037878d91ec3a75ce01aae671e689e68b037878d478dd7806ab5c79a2762c1b2e93a53adc1b3c3a873c3a8db3443a80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrrllrl pass_llllrrrrrrllrlrrrrrllrllllllrrllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrrlll pass_llllrrrrrrllrlrrrrrllrllllllrrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x78d71371723cc6b5cd06b5cc39a6e1c0f4a8e95734e6c3a8ed344ecc584d56cf0cea4ea585d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllrllllllrrll pass_llllrrrrrrllrlrrrrrllrllllllrrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x77878371e1d3cd8de03ce3706e3c356cda037c707c70e66ec3b1ae0f46ecf0003c66ee3c0ee3c1e38d5b3680de61d35e370e7801be383cc6cf1cc737803d1cf3c380f1c6ad9b41b34de1cd0ea86cd3c6c3aa36e4e511ccdd874f41cde6039baf01cdd06b8ec4f163b3c1e38db341ccdcc359cd8700e6e87878e4d68e9ae1cd81d8e674359b48e797076358356b33935800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ae6c7376039be06f41b9394ee1cce86ce8d73440e6ec1b86e4e53b1ae86e8d6e1076358d71d23799b81d9e0f1c76680dad8ba4e940
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrrrlllll pass_llllrrrrrrllrlrrrrrllrllllllrrrllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x73771e039bcc0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrrrllll pass_llllrrrrrrllrlrrrrrllrllllllrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccf61d373639e8073771e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrrrlll pass_llllrrrrrrllrlrrrrrllrllllllrrrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c70e66f8e0f31b3761cc7377003d1cf3760dc00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrrllrllllllrrrll pass_llllrrrrrrllrlrrrrrllrllllllrrrlr
