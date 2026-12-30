module

public import PeakReview.Proofs.BoxExtended.Part041

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7833 leaves, numbered 324539 through 332371 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lrrlllll : extended.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b364e71736235e6e5c83b83ba1c1b586bb561789e28de52ea9c38e41b5c36e83a61ae99b0dad30e935b361d335c9ad0720d78e272a78e33d1b5c86c635d315ad6ca4a0
  decide +kernel

theorem pass_lrrllllrllllll : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b68
  decide +kernel

theorem pass_lrrllllrlllllrlll : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b359d1b8b64e5b20e356b6351c365b5523955b62b9495ca365a6e2d91ce38d635b1c738e06ccd8e71b1b30d9a6c71b8dd0dc359b01ce5ad3a06b53a3a7435ad8d41b2d92e5b24e6c71ce361b2db11ad369b3838d9b86c396c8363659ca5b33371c68d546d41b8dc36336b514b59cc66b4d68d6c6b436c351aa8db2b22e556d96a8e2e5250de4a3aa4
  decide +kernel

theorem pass_lrrllllrlllllrllr : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ba3a74370d35ace86cd8d5b2c1c6d360e99d26c66ab94b97338c6a3688d99ba3466b58d6ccc35ac6b64369ad8d6c0d6b06ce96335ad8c6b51e4e86b2d6b1a8683672b97236572835d24
  decide +kernel

theorem pass_lrrllllrlllllrll : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.l.l pass_lrrllllrlllllrlll pass_lrrllllrlllllrllr

theorem pass_lrrllllrlllllrlr : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7371c72f035b1b39c38e75b06e873980dba43d1e86d0d9c6e2e4f16e21b35c3b61b67306e1e3d0db701d9c36b8d6838eb61b67306e01b874f16e23a6d8b71b460e6b80
  decide +kernel

theorem pass_lrrllllrlllllrl : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.l pass_lrrllllrlllllrll pass_lrrllllrlllllrlr

theorem pass_lrrllllrlllllrr : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cecd82dc70db91736b43835cae51b8b3716c8da716d2871c9ae5b2672a388
  decide +kernel

theorem pass_lrrllllrlllllr : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.l.r pass_lrrllllrlllllrl pass_lrrllllrlllllrr

theorem pass_lrrllllrlllll : extended.l.r.r.l.l.l.l.r.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.l pass_lrrllllrllllll pass_lrrllllrlllllr

theorem pass_lrrllllrllllrl : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8
  decide +kernel

theorem pass_lrrllllrllllrrlll : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ba5e6236397372e4f209e46cb6cb692e5b2470f21cdd3a0d8f16c9cb711cdb0b66e1c365b6a21ace66c366736383666c6e3639c1b4cd8e6b61cdc1b601b7920d9792f24d6d8e1e46b6b91c3c8383ce17927663a3b311b1b939c6ce0e366a6d35b06c365b948dd3a3a471b2b66b13872d90e6e1b1b4d86d8d6c366e0d9b81b38d9c6b2738d9c1b0738e4e68d8d6b1ad46d386adb10d99ad2b6744e0372e4bc906cb6b64bb24701b0
  decide +kernel

theorem pass_lrrllllrllllrrllrll : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cf25cb7139720
  decide +kernel

theorem pass_lrrllllrllllrrllrlrll : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cd8e6d8369ad86d8d9b380d9b61b366b40e96b4d721ce8da6b580e5ccd8c6b66c61ada63c86cd6359b2c35ac6b5980ecdc1dc70738d9b1cdc0e66da3606d68d6b4366b91acd99b01bc93a74764e81b370d8d9b0e6e1cdc1b86e370dc0e6c7386cd86b61ce367439b1b39a0db50da674e86d0399cc6d1b8cd98dd1a7381acd98cd9b86c6cdc361acd9a03a5cb93c86cb4dc5b23671ac6d2d900
  decide +kernel

theorem pass_lrrllllrllllrrllrlrlr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6e39d8371ce0e6e70366b1ab6661ad8d6cc1b936c6b603770f21ce3b1d81b86b4d96c8d9c6cc6cd8e39c703669b3661ad358d6c738d80e72d672d00
  decide +kernel

theorem pass_lrrllllrllllrrllrlrl : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.r.l pass_lrrllllrllllrrllrlrll pass_lrrllllrllllrrllrlrlr

theorem pass_lrrllllrllllrrllrlrr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6dc8e35ace86cd8d66cb41c3716cd9d1b2d9396e20e0de49d8ee0ecd8766c06e1b2ce5b236719b62d90d666ce3586d2d9b1b1c0db41cf25d9c3c838e5c9e46e2da4e5c873638e71c36c5cdc236e1cdc1c6ccd86e5c8e35b49c06c0
  decide +kernel

theorem pass_lrrllllrllllrrllrlr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.r pass_lrrllllrllllrrllrlrl pass_lrrllllrllllrrllrlrr

theorem pass_lrrllllrllllrrllrl : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.l pass_lrrllllrllllrrllrll pass_lrrllllrllllrrllrlr

theorem pass_lrrllllrllllrrllrr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6f3879c0ecc7986b9b70730ee36036e90
  decide +kernel

theorem pass_lrrllllrllllrrllr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.r pass_lrrllllrllllrrllrl pass_lrrllllrllllrrllrr

theorem pass_lrrllllrllllrrll : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.l pass_lrrllllrllllrrlll pass_lrrllllrllllrrllr

theorem pass_lrrllllrllllrrlr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e38e6b93e21b36371c73b83706e38ed1d9b06e01e0f16f2790e746cbc9b66d070e5cdd3c820e0
  decide +kernel

theorem pass_lrrllllrllllrrl : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l pass_lrrllllrllllrrll pass_lrrllllrllllrrlr

theorem pass_lrrllllrllllrrr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1de44ee2365bc93b89e472e74b95e41396d883872de4bc910
  decide +kernel

theorem pass_lrrllllrllllrr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r.r pass_lrrllllrllllrrl pass_lrrllllrllllrrr

theorem pass_lrrllllrllllr : extended.l.r.r.l.l.l.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l.r pass_lrrllllrllllrl pass_lrrllllrllllrr

theorem pass_lrrllllrllll : extended.l.r.r.l.l.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.l pass_lrrllllrlllll pass_lrrllllrllllr

theorem pass_lrrllllrlllrl : extended.l.r.r.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8cde871a367174cd6ca7943630d9b871d723ae439b35a836706b368cd6b631ad91ae4e86b5aa7506a0e73ca0
  decide +kernel

theorem pass_lrrllllrlllrrl : extended.l.r.r.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6de48
  decide +kernel

theorem pass_lrrllllrlllrrrl : extended.l.r.r.l.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73e0dc3b61ec1cdad80df1d071b66d83c6ce39b1b36037903c7706e8ecdc07370e73681ba4e746cea06b5b18d6b630f31d0d6b946b58d6b01dc2ee370766c0ed1d9b06cd9b8c399b8d8e700e74bb279039c6e1b361cdb838dad874e86e0738e70e6e835b0e5e3b81cf0d9cd81b721ad4f23a7439ae806ce63639b86e1b4dc1d3a3371b035ba319bc3730e70d9b1b3586e36c0d674e8c06f24e5a72e46e2d4dc5b6200
  decide +kernel

theorem pass_lrrllllrlllrrrr : extended.l.r.r.l.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cb784f3ce08dbe1e701c6e36c35cb872d9c60dc1b8e3972cf21cb71396e88db471b386e2d9ad35a8701c0
  decide +kernel

theorem pass_lrrllllrlllrrr : extended.l.r.r.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.r.r.r pass_lrrllllrlllrrrl pass_lrrllllrlllrrrr

theorem pass_lrrllllrlllrr : extended.l.r.r.l.l.l.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.r.r pass_lrrllllrlllrrl pass_lrrllllrlllrrr

theorem pass_lrrllllrlllr : extended.l.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l.r pass_lrrllllrlllrl pass_lrrllllrlllrr

theorem pass_lrrllllrlll : extended.l.r.r.l.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l.l pass_lrrllllrllll pass_lrrllllrlllr

theorem pass_lrrllllrllr : extended.l.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e70f3b02f475cc1b839cbc9dc416e366b4366c738f0de1c73700e0
  decide +kernel

theorem pass_lrrllllrll : extended.l.r.r.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l.l pass_lrrllllrlll pass_lrrllllrllr

theorem pass_lrrllllrlr : extended.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x78be1396dc88de49cf2396dc277105cf28d6a6b6943873764f20b69cb4f23715ca10
  decide +kernel

theorem pass_lrrllllrl : extended.l.r.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.l pass_lrrllllrll pass_lrrllllrlr

theorem pass_lrrllllrrlllllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d337270e5ca5ad9b1350
  decide +kernel

theorem pass_lrrllllrrllllllllrlll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x72d9b8d870d6e235b626e90d674e8d866e372369e4366b1ab946b58d6cc835ac1ad62e946d8ce9c731ad635b23c9d06c396b35c88366b0d9b86cd371b06b9686d378a3a75069b8d371b474f20db0d9a6e361e3e0d39c76c1cb072d365e4839d161e3b834e7476c1b8b0e572d3a3950d65d24de70a71d48b99b636c1b62e6c472da74396b4c1b334d96c8dc71728d99ad3586b4cd641d2d35d21d9b60f3834da6ce61d9b06ccb0f256b64e8d0d965ad9924752a1ab648
  decide +kernel

theorem pass_lrrllllrrllllllllrllrll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x74e5b3630de26b6c43c5cdc386b62d74946d2dc73706396b35a20
  decide +kernel

theorem pass_lrrllllrrllllllllrllrlrl : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x739da0dc6e0dc6c6e3703673c1ce3c6e06ad9366c6b3581ad8d6b0d69b90e6a6d35a06f17708d8d9c6b49acd68e6672e41b503c79c1d6c3736078f43c6da076378dc0db26cd9d03b361b99b3075a36cd8073c371cdb039b86ce6d0366b1ace5a1b36366cd03c9d1d386b4e8e9d0371db0736c3ce06d8e6d0d9ad1b366c06b4b969369d1ad63c81b33666b0d6c66e36343596cd8d86d2e66e183671aa6cd6359ca00
  decide +kernel

theorem pass_lrrllllrrllllllllrllrlrr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8de0dc736c1b3c6e06e36d0e786d6371cb9c00f1e1b70dcf01cd8e6c6cd835ac39b61b39e0dc78dc06e39c35ce1adc61ae4dd200
  decide +kernel

theorem pass_lrrllllrrllllllllrllrlr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l.r pass_lrrllllrrllllllllrllrlrl pass_lrrllllrrllllllllrllrlrr

theorem pass_lrrllllrrllllllllrllrl : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l pass_lrrllllrrllllllllrllrll pass_lrrllllrrllllllllrllrlr

theorem pass_lrrllllrrllllllllrllrr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73a5b39c3a0d78c72d6cd1836e1c7370db81b34dc6e838e6e1b3706d35b0da6b606b371a06ce70ce7878db06cd83673319b38e7435b1ad61b636835b00e71d3a3a60
  decide +kernel

theorem pass_lrrllllrrllllllllrllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.r pass_lrrllllrrllllllllrllrl pass_lrrllllrrllllllllrllrr

theorem pass_lrrllllrrllllllllrll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.l pass_lrrllllrrllllllllrlll pass_lrrllllrrllllllllrllr

theorem pass_lrrllllrrllllllllrlr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x76e0de33b8780dc7370e6c371b1b8d81b398e71cdc1ad878ec369cd683d1e1cd8039e1d68de40dcf0f81cdb86e781b8e6e806ce396e8939b1b61b72363ac6d6c1b4396d6881d788de2db10da72a6b98d95039b17368f069b62d9b370743961b370db50d4da9c748b9c731b4d68da741b1b8d371b0db2d50e5a472a1ad26ada6d1ce864d5bc538ea4c88
  decide +kernel

theorem pass_lrrllllrrllllllllrl : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.l pass_lrrllllrrllllllllrll pass_lrrllllrrllllllllrlr

theorem pass_lrrllllrrllllllllrr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b7838e73b81b70369ccdb6270786b64d5b638c88d9f23e41d873c3733c781b36c6739c36c039e3c06b4f27474c38e5b8c69adb1361b363366d1b834db1736366e0da1cb06cd680
  decide +kernel

theorem pass_lrrllllrrllllllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.r pass_lrrllllrrllllllllrl pass_lrrllllrrllllllllrr

theorem pass_lrrllllrrllllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.l pass_lrrllllrrlllllllll pass_lrrllllrrllllllllr
