module

public import PeakReview.Proofs.BoxExtended.Part037

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7842 leaves, numbered 293943 through 301784 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrllrrrrlllr : extended.l.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6cd9be0760d66c6cde39c0f3a6b403ace1acd9d8d9b0ec79c06e9ad1e803b46d3c875a3be0bc787b06036731cce47936730759b0d69ba4cd83ad1e9d19a6c0366e5c876c1b8e1ce8f435c1b366c6cd86ce6399ce03cc36cb399a6cd0760d9b38d939c738738d81d9ab06db2d90f01f38e44e3a4de8e741763670eb86cd70387a58b95b38d8d98741e9748b65a6b358d66c1c35d9481ab53969cb435ad351c6e1cb1cb361d35a3a6b437a0d8da6d961c355aa6d5871b300
  decide +kernel

theorem pass_llrllrllrrrrlll : extended.l.l.r.l.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.r.r.r.l.l.l pass_llrllrllrrrrllll pass_llrllrllrrrrlllr

theorem pass_llrllrllrrrrllr : extended.l.l.r.l.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1acd8d69c359ccf073370e5e03e2397272d1b39399c873a393cb61ad8d680e56b8d8d9866ab56a36b4a0e572dc358d69c16ab99a6a3ad28794b90
  decide +kernel

theorem pass_llrllrllrrrrll : extended.l.l.r.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.r.r.r.l.l pass_llrllrllrrrrlll pass_llrllrllrrrrllr

theorem pass_llrllrllrrrrlr : extended.l.l.r.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d5a9ad35a0e3b18ead4d5a871d88dad35a35a6b41c766ac31b5a6a6b4e5a0e3b460
  decide +kernel

theorem pass_llrllrllrrrrl : extended.l.l.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.r.r.r.l pass_llrllrllrrrrll pass_llrllrllrrrrlr

theorem pass_llrllrllrrrrrl : extended.l.l.r.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6dd3c8e9d04d748e5f2589cb90dcdb30dac6d9e460ed9874d9cf83c78f0037a3d01b38db31d1b93a1cdc72e4e71ce037372c0e6d35ce39c06dd01ba5d206ce378e4f1ce0c6db11b5ce39c18d721f1e1f068d9cb939c723673a369d00f3c3c70e7878f0367a3a7406ce59cb91ba71c806e9d1b930371c6e4b939b3cb906dc1b670da0e80
  decide +kernel

theorem pass_llrllrllrrrrrr : extended.l.l.r.l.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cdb1e38f1c371e1b8f00e73672e40db1b39c726e38f1c0736d6036b4d9b0dc6e1b8dc1cdc3c6e01b8db1e38e70dc71b8e01cd8d66cd86ec3c378783746f07b0dc036c6d8e5c9e38f1c00
  decide +kernel

theorem pass_llrllrllrrrrr : extended.l.l.r.l.l.r.l.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.r.r.r.r pass_llrllrllrrrrrl pass_llrllrllrrrrrr

theorem pass_llrllrllrrrr : extended.l.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.r.r.r pass_llrllrllrrrrl pass_llrllrllrrrrr

theorem pass_llrllrllrrr : extended.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.r.r pass_llrllrllrrrl pass_llrllrllrrrr

theorem pass_llrllrllrr : extended.l.l.r.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.r pass_llrllrllrrl pass_llrllrllrrr

theorem pass_llrllrllr : extended.l.l.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r pass_llrllrllrl pass_llrllrllrr

theorem pass_llrllrll : extended.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l pass_llrllrlll pass_llrllrllr

theorem pass_llrllrlrlll : extended.l.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cec2f1f04ec7867b89d0f9938236c6b666c86cd68d67370e3c6981b68db60753a3cb1d9839d1ce81b3639d19b636c3706cce9c60d9b1d38cdb1e61b0d7320e6cd86d9a0f1d85b9361ab5ad3a078ec374758371b839c399adb83a1ccdae618798f306cd56b91aad94074e8b746c6e360d743747586b1bc361d2b46b4ba4873d8e23969ad9ae1b35873c36c03a7946cb4daa00
  decide +kernel

theorem pass_llrllrlrllr : extended.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6be139e179c3d3a08e786d3ad078f06e9386e369b98366c6e339b870e674e8c0db87366c0e59adcd607333b1b37073b077481cf0b6365b35a6b40e5ce1bc19ccd9c399af0e83b1e60e6b4f88d69adb1006f8f08d6b9c78e1ce39c039f1d846cd78f0d9e0e7873c000
  decide +kernel

theorem pass_llrllrlrll : extended.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.l pass_llrllrlrlll pass_llrllrlrllr

theorem pass_llrllrlrlrllll : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x78b64e5b6236b9515b28e746b39686cd8d9b81c74ce9d0e1bc93a9d91ad9935cd882e5672b946b39b168f16b98e21c1acdc5a8d5b4a399b386cd9838dd24e5b49e472a6ae65c35ab48d5871d520
  decide +kernel

theorem pass_llrllrlrlrlllrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d3a3635b31ada61ce8359b30d9c6b4e66e341ad38d99b8c6ae74606b5c35b381ad35cc3967363636e039731adc686d8e3636c6b61ce1b9371b600dc6cd721ce369adc601ad935b23a74396b66c31ad733461ae98d7203a7466b6c98dd30e706b46b5339c6c7370d86b9983699cccd97236835ad31b6983719adc361ae9986e39363635b1d1ce1aad6681cb365a34d5a647335a6b9983a66acd03a74731ad4bc980
  decide +kernel

theorem pass_llrllrlrlrlllrrlll : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad52d6c98ea8
  decide +kernel

theorem pass_llrllrlrlrlllrrllrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b722db24e5b236aa54d9b1b3586e36c1b874e8d36872e939d1d3a0e355ad6351c1acd4b5b13a8b6a50
  decide +kernel

theorem pass_llrllrlrlrlllrrllrrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d3a3635b1ae61ce0d6c371b35a1b38d69ae606d8d6e073635ad0d9ad1ad99c0e6e1b8db01ba4f239c35b331ad51b93c80e9c66b66363a706d1ad335a6b0d35b31a359a65b3239690
  decide +kernel

theorem pass_llrllrlrlrlllrrllrrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1accd99b1ae0d6c67363639b0da0e5b386b5a60d66b46ccd96c1acd9a3666b3603a669d3a3a60dc71ce1b36361b4d8d8dc6da1b81b8e6c36c35b0e74731b360e5c9ae471ab535b1ad0d81ad3666c399b1b8e366c0e66cc6b661b38d8dc6c6e1b4dc01cb4b9724d66cc6b646cb670d7206cb66c6c6396b28d6cd8c6b5b10d665ab658d40da5d3a34dc7383872d651ad6a63721b333694b65b33631a86c9b36358dc6c36b43593729c4b719b386b46cd8d691a356cac88
  decide +kernel

theorem pass_llrllrlrlrlllrrllrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.r.r pass_llrllrlrlrlllrrllrrl pass_llrllrlrlrlllrrllrrr

theorem pass_llrllrlrlrlllrrllr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.r pass_llrllrlrlrlllrrllrl pass_llrllrlrlrlllrrllrr

theorem pass_llrllrlrlrlllrrll : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.l pass_llrllrlrlrlllrrlll pass_llrllrlrlrlllrrllr

theorem pass_llrllrlrlrlllrrlr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6b4ce9d1cc6b635a3a741b0d974ccf27474c30d6b531ada60d99c6739b60b6706b8b5749c46d339d1a6dc1d0e99d3335d230359ae90
  decide +kernel

theorem pass_llrllrlrlrlllrrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l pass_llrllrlrlrlllrrll pass_llrllrlrlrlllrrlr

theorem pass_llrllrlrlrlllrrrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73c370dc6e1b8dc0e6b367306e366cd81ad9b0d6c6cd607a38e6b474e81b36366c731ce36371b0366c6cd635a733603726ce35a6b40da6cb99c1ad8e5ccd8c1b8d9ac366c6cd600d9ce1b98738ee1e0f1e1da36d806e370dc371b61b835b30e6c6d8db06cdc1b3a369b60dc7381ad98d6d23a7435b1ad61ad8d6cc00f25cb6c4e5e21b8b9c70dc5cdb08dae1cdc1c6e8dd0f07397382d6ce1ad8d6c1c035e272d9ccd861adb18d6b621cae5a3656d28dc67370e38763399a6c40
  decide +kernel

theorem pass_llrllrlrlrlllrrrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad98d699e8dc36d1ce836835b4c6b5b318359cb91b2cdc5cc86b365b0d99b38e36c03d1b1d3a3a740
  decide +kernel

theorem pass_llrllrlrlrlllrrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r pass_llrllrlrlrlllrrrl pass_llrllrlrlrlllrrrr

theorem pass_llrllrlrlrlllrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r pass_llrllrlrlrlllrrl pass_llrllrlrlrlllrrr

theorem pass_llrllrlrlrlllr : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l.r pass_llrllrlrlrlllrl pass_llrllrlrlrlllrr

theorem pass_llrllrlrlrlll : extended.l.l.r.l.l.r.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.l pass_llrllrlrlrllll pass_llrllrlrlrlllr

theorem pass_llrllrlrlrllrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x792d5b626b90f327646ba5d4e86e7070eb20
  decide +kernel

theorem pass_llrllrlrlrllrrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72cdc6e1b1b8e7837036673b0db1b5a0f1ce0dd3a1b9c039e19cc6dc35ae0e70d9b686cdad078f01b9334d9ad1ae66c1b397235b38d81cdb0d9b60758e8d6cc7439d1e3a00
  decide +kernel

theorem pass_llrllrlrlrllrrrll : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x74ba93a5d236373a1b46c6d8d9ad0d9ad1ad3666cc0e6c6cdb03a746b64d6c873a36c7601b335ccd87661ad9c6c3a1b63a35ad1d06ba5d20762eb139723635a6ccd986cce6c71b4d81b3363999ccd0d99b8b4d581b6366b436746b366c06b399c3b2356d2790db47586b5a3a80d99ad9b0e8ecc4d6cc747662360733639b86c6cdc360d99ce367439b0e5c9a0d9c6c73635b839c39c6ce873701b33b1d1d89cb91b01adc4f235ba524d6ce31d91ae5d26a6c3a80
  decide +kernel

theorem pass_llrllrlrlrllrrrlr : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x758ea35ccd86b99a0e71b3b03749c3666cc73a339b61b81cdc38e70d9b61b366b41b3706cd8d9ad0dc73601cdc38dc6e1b0e6674e8d839b1b36c1cdc1cbb1d0db81b3366d0e5ad3a0db1d0d99acd986b4cd6c6b606dc35ce006cda35a6ccd9835a71cce4e66738c06cb9b84d6dc88d9c66b5b0e74386cb72738d9d07035ad86b719b06b356cc3666e370d8dc00
  decide +kernel

theorem pass_llrllrlrlrllrrrl : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l pass_llrllrlrlrllrrrll pass_llrllrlrlrllrrrlr
