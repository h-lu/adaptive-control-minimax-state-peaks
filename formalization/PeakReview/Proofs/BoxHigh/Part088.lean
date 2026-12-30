module

public import PeakReview.Proofs.BoxHigh.Part087

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7927 leaves, numbered 682051 through 689977 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrlrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c761e70d9b0763ce0ed8dd8d07370da6cd00de3b07c3b873701b34d96366d1b26cda38e40f707c6f1e039c6d39ac07cdf00f8ee1cdc0f61e7c0dc6cdb007e0fb03c69b38d1b70d9c39c6d1b201cdc359ad0d9b470d9b1b336586d686d630de387c3b86cd81cb358d9c726d3306cd639a6cb0dad06cd8d935b471c8e71b35a1cda38736399b2c36b436b183669b2ce5835a72cd61b406cdb0dc70e6d86d1b4c371b4e6c1cdc36a1b98e71cd8d90d69acd835a6cd1b03966b1b58cd36580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrrlrllrrllrrl pass_llllrrrrrrllrlrrrlrllrrllrrr

theorem pass_llllrrrrrrllrlrrrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrlrllrrllrl pass_llllrrrrrrllrlrrrlrllrrllrr

theorem pass_llllrrrrrrllrlrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrlrllrrlll pass_llllrrrrrrllrlrrrlrllrrllr

theorem pass_llllrrrrrrllrlrrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e70d9ada0e6f0734d9cb06cdb0da0ee3c763701cde0e69b39606e760f1d8f380dc726ccc6cdb0d98d9b46c6c8399ac7634d9c721ad359a035ad1c726d2c6cd3999cb0da8da935a6b3471b20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ce39b1e3399a0dc6e61ab5a0f1b63647636c366d86e381acd3659cb06cd3659cb0da0fb07dc07639c371b46d23cdc1b8da1cdc35a6cd0da734701f0db1c8ec6d86ce6c371c0e59a6d334d960770d9cd839c6d8e672c1e36c36b03bc373b01ce36c73581f83ee03b1a6ce391e70d9c39b86d61b63039e391e3c39b86cc1ad3966b00d9cd1c726d63346ce58dc726cb0dad0dad18d69cb3586c6c8371c726d334736c36b0db18d69acd86c6c86b4d6680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7cf81dcc78ec6e00fec1f9c03ec3ce1b3683dc1dc6f1839c6d366800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrlrrrlrllrrlrrl pass_llllrrrrrrllrlrrrlrllrrlrrr

theorem pass_llllrrrrrrllrlrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrlrrrlrllrrlrl pass_llllrrrrrrllrlrrrlrllrrlrr

theorem pass_llllrrrrrrllrlrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrrlrllrrll pass_llllrrrrrrllrlrrrlrllrrlr

theorem pass_llllrrrrrrllrlrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c783dc3ce0371c9cb46cd9b439c6c371b61b5a1ad68c0f1c738e47639b0d9ada1b8e06ab659cb03c78e1cce91dcc78ec73039bc1ad366b037347c3b86cdb01aadc71b26da2d06ce53b1c9b8e390ea06ad5cb351749ca1cb34da7361b1b26ad68b90e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrrrlrllrrl pass_llllrrrrrrllrlrrrlrllrrr

theorem pass_llllrrrrrrllrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrrrlrllrl pass_llllrrrrrrllrlrrrlrllrr

theorem pass_llllrrrrrrllrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrlrrrlrlll pass_llllrrrrrrllrlrrrlrllr

theorem pass_llllrrrrrrllrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b8da7360d9b86d436c739a1acd686b3668e0e7e078d39636c6cc6ce39073639c6e390d69acd078f0e6c6c8ec7361b366d0e71c0e59b1b4b4e583966c6ccd3961b5036969ca6b359a33936960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7cde03b9e0f1d8db8073f0366b1d8e4d99a03de3b07c3b1ce7007d879c366cdb01f383be0de3b01ce39b1e339c7200fb07e701cdc3670e71b1b2366cdb0738da86e378c359b34366cd1c00dc78f1a1ace59a1b34d9ac386cd4d9c726d2d0ea356b4473b0ee1b360ec79c1d9b9839c6b5a0365a72c7370e364d6b45a0e6726cb1b368da4d6d1c721ab5a0dc6d86da31b4d9ac363646e378f03669acd60e69b3961b0e69b2c736364e71c721ab5a1acd68e06b4d966b06b34da59cb0d80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrlrrrlrlrl pass_llllrrrrrrllrlrrrlrlrr

theorem pass_llllrrrrrrllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrrrlrll pass_llllrrrrrrllrlrrrlrlr

theorem pass_llllrrrrrrllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6e3dc1dc371b9a0356e33a4e960dc9ac6cdb0dc70e6e1c6d21d50d9a6e3a37318db1721c6ea5988
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrrrlrl pass_llllrrrrrrllrlrrrlrr

theorem pass_llllrrrrrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l pass_llllrrrrrrllrlrrrll pass_llllrrrrrrllrlrrrlr

theorem pass_llllrrrrrrllrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1dab59a2d35152
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1fcac59a2cd152
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b72728b9394e9e878d91bb8c3a6b606ad719d49a86d8b9394f19ab6686cd3c6c3a1ad3390e86b4d39b1ac3a8dad344337b31668b344
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73357360d9a7361d50e69cd8751b727288dcdc39bcc073760de839c9cb1e70e67683679a1ae6c2073d8370e7272c798d79a0d79a1adc20ec6ba1ae8db11bccdc0ee3c1e38d6cd01ab5ce175275280d5aaf46e26e2e42f2a4f2a50d5b93945a729dc399d0d9d1e688e9e69ce079a6e0dc786d9a035ae6c2ea4ea50dcd169a9ce370db4d43669cce721c3669b8e721c7958870f3169a9b8f0d6cd0d9a6e39c870d9a6f0e6871d668871f2cd1668870
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrlllrrllrrll pass_llllrrrrrrllrlrrrrlllrrllrrlr

theorem pass_llllrrrrrrllrlrrrrlllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ab5e17527528b9394
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrrrlllrrllrrl pass_llllrrrrrrllrlrrrrlllrrllrrr

theorem pass_llllrrrrrrllrlrrrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrlllrrllrl pass_llllrrrrrrllrlrrrrlllrrllrr

theorem pass_llllrrrrrrllrlrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrlllrrlll pass_llllrrrrrrllrlrrrrlllrrllr

theorem pass_llllrrrrrrllrlrrrrlllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1c
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x72ae71c79a274b0ba93a535cd39b073639e0ecd0738dc3a8d5b3611de1e0f1c6d363678e40f19b3723761d3581bc3c6a3d1bb03956cb4e58072ad9a9ccda1c7589e54a1ab66b0b93a94d9b1b3c6a1ad686b3568c6cb394e726e2c3a36a43a86ad9a2e9394f1b1cddc06ab727286e9394eb8738e1cce3b10e1b4d3b1ac6e90e3d2b10e3e59a2cd10e36e59a2d344
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad3966a3393a94d6c5a6d2c73368da4da73471c86d686ad689cb34dad169b2c38da43a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d4ab966a6b633936a5871b527964b0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6f703ec0dc9ca770dc4e671b483c6c9b8ce476399c35b46d886d6683e1b26ae91d3ae60ebc1b3c3a81f31661d2ad9b871b26d68b423c71e635b0ecd86d36383766c1dc783c71b5a01bb60ecf06cf0d8379c1e635ace680da59cb1b3c38d9356d1681be383cc733669cd80f46f363780371e1d46d689ab668b91ccd69cd83669cd86c39b1cd86ad686b4d9a380f1c6ad686b39a3873639b0da8dac46b9b1cd839b1b86d4371e1ad366c1ad366c381aada59cb00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrlllrrlrlrlrrl pass_llllrrrrrrllrlrrrrlllrrlrlrlrrr

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrlllrrlrlrlrl pass_llllrrrrrrllrlrrrrlllrrlrlrlrr

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrrrrlllrrlrlrll pass_llllrrrrrrllrlrrrrlllrrlrlrlr

theorem pass_llllrrrrrrllrlrrrrlllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cab67c398751b59a27662c2ea93a94
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrlrrrrlllrrlrlrl pass_llllrrrrrrllrlrrrrlllrrlrlrr

theorem pass_llllrrrrrrllrlrrrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrlllrrlrll pass_llllrrrrrrllrlrrrrlllrrlrlr

theorem pass_llllrrrrrrllrlrrrrlllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1aaecd1669cd8e6f03ac8d57a35c4dc5a13578dc4e585d485f2a549e9528
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3c3669b3720e66d1bae0ee1ccc1e54366c7b0e61e546ad5d274a2399bb83b1ae83d1bcd37007b0e9e69b80e6f8e0399d46ae689ae68b479a73839b1b86adc9a8371e1b6686cd366e4301cdd780e7cc0d74762762c76783c71d9a0f19d61ab9b083adc1b8f0ea1ce3a8d5cd11e6399b363d1b035cd39b073639e0d6e4e501ab56cda17549d4a0355e2cce67986b9b09ae6c2ea42f52a4f2a50
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7b8f03b8f078e356cdc80fc61e635ec3a7839bce0039a6e1d46da689d9a2c78e369a6f43c6e20de1ce46f383cc6ba06d7169a0d9b91e8e9e81e59a1cabd1ad89ae2e420
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrrrrlllrrlrrrlll pass_llllrrrrrrllrlrrrrlllrrlrrrllr

theorem pass_llllrrrrrrllrlrrrrlllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x733e386b573606b5cd839a7361d41d3cde0e7cc03cd8de81bd0f0e72729d8d743d1ad8803f1b1cf70079b1bd03f0786e4d4ec6b873a407bd0f03e3878cde69b81d9e0f1c7506f8e0f31ae6c736001cd8e6c3aa355ce93944d5b93945c8e6ee06f41e8dc4f163ce1cce86bcc35cd841e70e71c399d1ada23a6b5b41e69ce0e66e1b0355b4b3941d8d743d1b623799b81d9e0f1c76680d6b9c2ea4e9435cc5a6a6e3c35ad0d69b3463667361752180
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrrrrlllrrlrrrll pass_llllrrrrrrllrlrrrrlllrrlrrrlr

theorem pass_llllrrrrrrllrlrrrrlllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cfa0d9f0dc4d974839b91d8ee683b9a1b39c381e950e6c7b9a0f986bc21e951aad9b8675275288
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrrrlllrrlrrrl pass_llllrrrrrrllrlrrrrlllrrlrrrr

theorem pass_llllrrrrrrllrlrrrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrlllrrlrrl pass_llllrrrrrrllrlrrrrlllrrlrrr

theorem pass_llllrrrrrrllrlrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrlllrrlrl pass_llllrrrrrrllrlrrrrlllrrlrr

theorem pass_llllrrrrrrllrlrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrlllrrll pass_llllrrrrrrllrlrrrrlllrrlr

theorem pass_llllrrrrrrllrlrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae67272c2ea4e94
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrrrrlllrrl pass_llllrrrrrrllrlrrrrlllrrr

theorem pass_llllrrrrrrllrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrlllrl pass_llllrrrrrrllrlrrrrlllrr

theorem pass_llllrrrrrrllrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrllll pass_llllrrrrrrllrlrrrrlllr
