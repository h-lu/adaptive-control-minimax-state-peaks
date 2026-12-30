module

public import PeakReview.Proofs.BoxHigh.Part215

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7575 leaves, numbered 1672949 through 1680523 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e3c3cf06cdb341aecd0e69cd8479c3b8e68f9c1e63d803e398f98763d80737837e380d59ec366e136785d480379b1be01dc7c0f1c6af19b901be3c0f8f06cdd7381d6e0f1e1d41bb8f03e3c1ccd9a6f43c6c800734f1b0bb344eb14e6f073f1e01b2ccf986ce6c26cdc2ea41ec39e1371748f8f073356cdc81ad5b3720e6c7361e540f52a1e364d9748f8e1ad5b3681d5cd839b1cd87503d4a8e9573639b0ea8d5bc4e51356e4d45c840
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x77cf01fc700f1e1dc783c71ab668399ab6686cd3e1e30c3e3c1ad9e3711bb43b387338077a1e3711f3c0f3c1aecd00f46f9a073771e01b8b4d367586d39a2734e6c2ea400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrrlrlllll pass_llllrrrrrrllrrrlrllrrrlrllllr

theorem pass_llllrrrrrrllrrrlrllrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79b1cde80fc1f981abd1bc26f0ba903f0786af1b89b8b41e353723a75cd07734367843d2a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrrlrllll pass_llllrrrrrrllrrrlrllrrrlrlllr

theorem pass_llllrrrrrrllrrrlrllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7e60fc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrrlrlll pass_llllrrrrrrllrrrlrllrrrlrllr

theorem pass_llllrrrrrrllrrrlrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7f3639bc01f7cf01f9800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrrlrllrrrlrll pass_llllrrrrrrllrrrlrllrrrlrlr

theorem pass_llllrrrrrrllrrrlrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7bf1b1e8de803f379b1b80dfc3c000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrrlrllrrrlrl pass_llllrrrrrrllrrrlrllrrrlrr

theorem pass_llllrrrrrrllrrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrrrll pass_llllrrrrrrllrrrlrllrrrlr

theorem pass_llllrrrrrrllrrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrrl pass_llllrrrrrrllrrrlrllrrrr

theorem pass_llllrrrrrrllrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrl pass_llllrrrrrrllrrrlrllrrr

theorem pass_llllrrrrrrllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrl pass_llllrrrrrrllrrrlrllrr

theorem pass_llllrrrrrrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrrlrlll pass_llllrrrrrrllrrrlrllr

theorem pass_llllrrrrrrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7fb9f1f00f1cdb760e73cf0001fc76378e6f1e03c7636c01ec3b1bd1d358738000ffd874db06f00fa00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrrlrll pass_llllrrrrrrllrrrlrlr

theorem pass_llllrrrrrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f70ff9b1be00fbe60f003be6c780fcc07d0f83cd8e781f0f0d5e3535a078cd69b2399b1e347507e1e0d9d38e68dc6d039b2d472e4c03dfc39bb801e3c79bb07c39b9680077b41e3c7503ef01fc701f1b83c78738d39b1a839c66cb64c3cd8f1a1f0e6c39a96d21b93355001f31fd87637b0ec6c3c681ec3a7501f61d3463ea19b94f1b1c9ad28d54d07a300
  decide +kernel

theorem pass_llllrrrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrrlrl pass_llllrrrrrrllrrrlrr

theorem pass_llllrrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrrll pass_llllrrrrrrllrrrlr

theorem pass_llllrrrrrrllrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ab592d2d55a4b4
  decide +kernel

theorem pass_llllrrrrrrllrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ae5d274b0ba4ea53c71ace66d06cd8fc1d8d60f2a1b368f1cc3ab0d56cd3611add8735878dc0f473c1cf41b38da4d68ec6cc6cd039c786d2da4736358dc68d5a81aae59a6b34d617549a86ad9749ca2e93a94dae4733c3a86cce4798d6cb90d9b306ab699a6a1ab64ba4d4e69cc6d1ab64c6b431ad2d692d09ab52d2d55a4b42
  decide +kernel

theorem pass_llllrrrrrrllrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b8dcd720d9f0f86e307950db91ed0e6cc1e95a1ab71c7526b4235d3ae6c0eb9a1cd8dc3a83e6c781e6396cb501f8f80f8f078cd9a6cd80f91d3e36360366e1d1b66a26d9a2e47c3369a9ce360e71cd1b8e686d690d99c99b2d481ec39ac36c3599a96ad2396ad1b2e4d1ad1d4d98d46aa0d5d2b4e6c7361d46ada689ad0bca9350
  decide +kernel

theorem pass_llllrrrrrrllrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrrrllllrl pass_llllrrrrrrllrrrrllllrr

theorem pass_llllrrrrrrllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrrrlllll pass_llllrrrrrrllrrrrllllr

theorem pass_llllrrrrrrllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1adc9cb0ba4ea94
  decide +kernel

theorem pass_llllrrrrrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrrrrllll pass_llllrrrrrrllrrrrlllr

theorem pass_llllrrrrrrllrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7d83ec0f8e3c7078ec3c3669a6cd21b3354798e71b4b50d5a0fc3e07c33c7361b3474d6b439a06ce5a3969879f039f07b0da3c6c6b40d9b1ad306e366358ec6cc6a356a8d65b3493539c5cd266b2d5310
  decide +kernel

theorem pass_llllrrrrrrllrrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7d874de39a3c6e01fc603ef60f01f607e1e391f30e9b5a03d8763d06f6701e2cd4d6e686cdc3872e38ea40f47387c1ab4d4e6cc6b41b8d935a3b1ad86cd836b4d03cf60f07d0e3b8e1e3369a6cd81ad68e5cc70737363c0ec73368078ce9b1cd1e3983761cd61e3706ccd8d6359b1a803f21f81e6c6e0e71e1b2d90d99aa3b1b365c873341f863973636371b40d6cb91ccd350f1ce71cd81cda35c9839a6c73361ad46ad649a9e34e4cda5b498d40
  decide +kernel

theorem pass_llllrrrrrrllrrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x767e0ee1b36d00e7e78e700734db61b70e1ce73438ead10373707a39e701b9394d6b9a1b3c6c3a86d3369078e4e5d23b8f1c1b8f835cd3606e35b2396cc7036d668b4d40
  decide +kernel

theorem pass_llllrrrrrrllrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrrrllrlrlll pass_llllrrrrrrllrrrrllrlrllr

theorem pass_llllrrrrrrllrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7fc1f600fcfc00
  decide +kernel

theorem pass_llllrrrrrrllrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrrrllrlrll pass_llllrrrrrrllrrrrllrlrlr

theorem pass_llllrrrrrrllrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f98ef1c8f61d8d6d007f1eb07c00
  decide +kernel

theorem pass_llllrrrrrrllrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrrrllrlrl pass_llllrrrrrrllrrrrllrlrr

theorem pass_llllrrrrrrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrrrllrll pass_llllrrrrrrllrrrrllrlr

theorem pass_llllrrrrrrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e7c7c039fc06cf1ce1e38ec40fc1f6073963b706dc3a1b3635a41ce71c8ef81be0dcd681b35c8d9cc6d40d6e6a2e4d40
  decide +kernel

theorem pass_llllrrrrrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrrrllrl pass_llllrrrrrrllrrrrllrr

theorem pass_llllrrrrrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrrrlll pass_llllrrrrrrllrrrrllr

theorem pass_llllrrrrrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7df07c3b1b3600fe8e9d83c73600edc1cde3983a1b8f8763660dcb350da73a36c4d96847f076e0e78e61d41fc3c6a3d1b80f8cd1e38d696a03df8079f039c6d3c6a6cd01fd0c3cc6e9d1b478d01b8e3b44db935168fb07d06e4e53ae4734e31ab41f0de139c71d48f8c6b5a7341d39660f64a87358d39933596a903d61d3587b0e686ccd64b5691b3a5c8e699c9a35a36a72d31a8d540
  decide +kernel

theorem pass_llllrrrrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrrrll pass_llllrrrrrrllrrrrlr

theorem pass_llllrrrrrrllrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1aba55cd8f878c3a8d5aba4e944d6e93945a1795279528
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ae956cf0ea35b344d5b345c85e549e9528
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ce35e3536839b1f60f1bc21e5439a7c3e1b887546b71749d288d6eb60ee1cf0e0fc707c70e66cd3e1cc01f8e0f38733573603d1d3cde0e7cc00d9e19d62758b1ccd9a6f0f1a0e6c73781d66839b1cde0766a1abc6e26e2e9081f30f31ad73603d1bb8e039c71e689e68b1ad9a78d839b1cdc1b69a839b1e1b646ccd9a30366b9b0734e6c3a873639c3a8d6d3511e6e1b837a1e1e39358e9b68736603c6734d8dc6c1b8da3c6c355ad3406ad678d4d686795275280
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrrrrrlllllrllll pass_llllrrrrrrllrrrrrlllllrlllr

theorem pass_llllrrrrrrllrrrrrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7cf80f3e078e35ccdc80fc707c635bae0ebc1ce3a0fc61d37339800e78676627668b1f83c369a9dc3663671e6883c6a6ba46eb703adc1b8f0ea07b459a0f19ce91bb3703ac73381f3459a874acf1e1d46ad9b09ab92e420
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrrrrlllllrlll pass_llllrrrrrrllrrrrrlllllrllr

theorem pass_llllrrrrrrllrrrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e76c1db0e6e1c1f8e639eb803cd8dee01fc0fa0dc9a9dc39c63999d8803e7e01e7e039c6cf1b26ae901fe60e0f8e1ae9d7341d6c399e1c1ee3c0f8f078e3669bc3c72001cdc3a36e4d44ecd163ee07e606e93a53ad873c3a8738e3b3441d70e7870e719d23e38733669e3606b9a7360e6c73707503b668b4d07c399365d23a75cd81d73839c787503e68b343a55cd8dc3a8d5cd344d5b345c840
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrrrrlllllrll pass_llllrrrrrrllrrrrrlllllrlr

theorem pass_llllrrrrrrllrrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x76e0e7c3c721d439f0f1c87546b9727288
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrrrrlllllrl pass_llllrrrrrrllrrrrrlllllrr

theorem pass_llllrrrrrrllrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrrrrrllllll pass_llllrrrrrrllrrrrrlllllr

theorem pass_llllrrrrrrllrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e0ee1b36dc80f987e1c35eda0ee6873c383e6c6f70079b1bd03ec1e1b9394ec6ba1b3640039762762c7e0fe3c039a7b0e784de17520f1c9cba479e0d6b66c0d6b66c1cd3c730ea07a950f1e26e2e91f1e0d6ad9b0366ad9b41cd8e730f2a07a951d2ae69cd8751b727289ab726a2e420
  decide +kernel

theorem pass_llllrrrrrrllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrrrrlllll pass_llllrrrrrrllrrrrrllllr
