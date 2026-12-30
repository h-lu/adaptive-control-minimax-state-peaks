module

public import PeakReview.Proofs.BoxHigh.Part216

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7609 leaves, numbered 1680524 through 1688132 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7e0f876e03fb81f407e1c3e3b703b7073c730ea0fdc1dc39c61f8e0f31ad9a736007f078d47a375ce00deb607f1e01b2e93a53ae6c1cd8dc3a86e3c3a8d5b3440039c6d89d8b47e0fcfc00f2729dcd0d9e3c61c39e385da6883c78e1ccec4771f80f87d81b353726cb03f071b4d3e1ce26cba41e34dd23a76875cd0d9b8703cb2076b35169a0f1c9cba479f0399af1a9ba40d9ad9b41cd8f707c3643ca81ea5474b3399b91eb60eb8738c1e951d2ad9e1d1ad689d9a2c26ab9979274a2ea420
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f878e61ecf61ced803b37d807e0fcf00e9a7b0e6e139e175200
  decide +kernel

theorem pass_llllrrrrrrllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrrrrlllrl pass_llllrrrrrrllrrrrrlllrr

theorem pass_llllrrrrrrllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrrrrllll pass_llllrrrrrrllrrrrrlllr

theorem pass_llllrrrrrrllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f0db1d0db1d1ba6b08
  decide +kernel

theorem pass_llllrrrrrrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrrrrlll pass_llllrrrrrrllrrrrrllr

theorem pass_llllrrrrrrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f7e00ff9f0f1cdb003fa3a7e1e3c47cc3cc6bcd0037e8e79b1b80df20000
  decide +kernel

theorem pass_llllrrrrrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrrrrll pass_llllrrrrrrllrrrrrlr

theorem pass_llllrrrrrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e3b81f31f878f11ecdf403b8dd3e6807f03f8f00d9a7cd0d9e136785d62000
  decide +kernel

theorem pass_llllrrrrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrrrrl pass_llllrrrrrrllrrrrrr

theorem pass_llllrrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrrrl pass_llllrrrrrrllrrrrr

theorem pass_llllrrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrrl pass_llllrrrrrrllrrrr

theorem pass_llllrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrl pass_llllrrrrrrllrrr

theorem pass_llllrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrl pass_llllrrrrrrllrr

theorem pass_llllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l pass_llllrrrrrrlll pass_llllrrrrrrllr

theorem pass_llllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73723e1b8dcd81bf0373960dc770e71b88750374a8e5c9a73e1e390ea8e5cce9396135cb93945c84dd1727529cdc71c8f37341cde0db506cd356a396c90f4a8d5b9ac2e93513556a585d48
  decide +kernel

theorem pass_llllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l pass_llllrrrrrrll pass_llllrrrrrrlr

theorem pass_llllrrrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7e39c3780ec6b350f463d87478c6b4b5a46b4d98b66931a9ab548e674da35a39a1e398dc359b16c86b4cd1ad4d926b4b54cd28d554
  decide +kernel

theorem pass_llllrrrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1fc39b0f61cd80eb1ad35a0fd87361ec39b01d68d69ad03d87361ec39a1b38e4d4d99a91cd8d9c35a366b46d31a8d5aa1aad1ec39a3d8734366696ccd2366c6b4c6a6cd8d698d46aa350f87c1d8e74399a3b46ce5c86b41e3b8369b23b1d9e306ccd983965cb93356a921cb4cd1f60fa0eb46b8da5b486cd1d6366cb435a0ec7c71b81b33661d3b0d9ac1cd8b9c4cd696c98b599acc43a5d266872ad699a4b2e9696ab499a4355aa668
  decide +kernel

theorem pass_llllrrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.l.l.l pass_llllrrrrrrrlllll pass_llllrrrrrrrllllr

theorem pass_llllrrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ff0fc03b1b3973620fe1c1d8e6738bc4039c738ce7187c3a3d87436696ccd20fd87635ac1e381b39c663d199b34a0
  decide +kernel

theorem pass_llllrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.l.l pass_llllrrrrrrrllll pass_llllrrrrrrrlllr

theorem pass_llllrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f9c0fa0fd60fb01f60fb03f0f81f0f839b61b347639b0d681b358d661e70e71cd8ce6c60d99b301ce36696cd239b173626a87e863ec19d8e6736339b10d99b23a6b443974a734b20
  decide +kernel

theorem pass_llllrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.l pass_llllrrrrrrrlll pass_llllrrrrrrrllr

theorem pass_llllrrrrrrrlrlllllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f0cd6c6b46b4d873343a6d1cd1cc6b4d6358d90e66c69aca6ca8
  decide +kernel

theorem pass_llllrrrrrrrlrllllllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7c7386c399cd8d8e60e66cb1acd583b1ad1ad360d69ac6cc6cd1acd2d91b334d4d51ad1acd358d439b1a6cd346cccd586b3351ad363586cb334b590
  decide +kernel

theorem pass_llllrrrrrrrlrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7d87635ce307a39d03e871f1b1b0e66cd8d98366ccc6b3560ec6b46cd80f866d8d9b0d69b0e69b074da398e635a6b1ac6cd03b31b399b1a1ad6366c0de1c6d8d68d9b0e6c6cc1cd8e6c39c6c3669ac6b360738d8d8d99b1a8d9a69b3306cd9a68d66ac35a6b06b4d3668d9a6c3669acd835a6cd1b0d9a69acc6ace0d966ac6b346b341b3363668d69b30d66a6c3659ac6cc359a6b46cd0d966b1acd3606b358d68d9a359a35a6b1ac6c8d669b1b26ad06d3636364d99a6a359a69b2c35669ac0
  decide +kernel

theorem pass_llllrrrrrrrlrllllllrrrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x733a6d86d35878d83d1ce1b1ad358d63660dc66b34d1b333560
  decide +kernel

theorem pass_llllrrrrrrrlrllllllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x763e38c35b31b3560e7474d83a6c731cc6b36363661b34d8d4d669a1b2cd58d6686cd35a3660e66cd3473336586cd35a1b4d8d61b333658d59a359b0d9a6c0
  decide +kernel

theorem pass_llllrrrrrrrlrllllllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7e60fa0fe70373b01f0f83e31ccd9b1b306cd9a68e59ac1d8d9ac35b1ad01f438f31b3586cd8d9a1d8d68d9a0e9b61b4d61ce361acd8d68d66c366c6c07c73a1c399d368d9a398367336346ccd9603f4736878e701f1cd86e0dc66cd8d98d9a07b30ec6b581d3730ec6cd839d86d360e69a6ccd1ab3586cd8d686cd8d68d9b0366b1b361ad361ad3636686cd358d9a366c6b03669ac6cd86ccd86cd8d636686cd36366359b1a839c6c6c6cd8d8d91b33634d9a61ab358d680
  decide +kernel

theorem pass_llllrrrrrrrlrllllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.l.r pass_llllrrrrrrrlrllllllrrrlrl pass_llllrrrrrrrlrllllllrrrlrr

theorem pass_llllrrrrrrrlrllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.l pass_llllrrrrrrrlrllllllrrrll pass_llllrrrrrrrlrllllllrrrlr

theorem pass_llllrrrrrrrlrllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fd1d3686e03ec0
  decide +kernel

theorem pass_llllrrrrrrrlrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.r pass_llllrrrrrrrlrllllllrrrl pass_llllrrrrrrrlrllllllrrrr

theorem pass_llllrrrrrrrlrllllllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r pass_llllrrrrrrrlrllllllrrl pass_llllrrrrrrrlrllllllrrr

theorem pass_llllrrrrrrrlrllllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r pass_llllrrrrrrrlrllllllrl pass_llllrrrrrrrlrllllllrr

theorem pass_llllrrrrrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l pass_llllrrrrrrrlrlllllll pass_llllrrrrrrrlrllllllr

theorem pass_llllrrrrrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7f60f80fd83e0733b1ad986d8d9a1ce8e680f61d8d6cc0
  decide +kernel

theorem pass_llllrrrrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrrlrllllll pass_llllrrrrrrrlrlllllr

theorem pass_llllrrrrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7ff8e6d83c73a01f6601f98798f3a398d81e8e9d80fb07c1f61d36878e0de19b635a359b0e66c0d99b34d8e46cd34d9983b1ad61ad35807f4383bc31b39c6c6c01fd87635b078e701d68f199ad2d07cc3b1b3503e61e635ce307a3a6d079d0e35ce31b36586ccd474d8d983a6d86d35878d86b358d6353666839b17266b2d4c36734c733561b33501fa3a6d0dc0fa331b3369b140
  decide +kernel

theorem pass_llllrrrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrrlrlllll pass_llllrrrrrrrlrllllr

theorem pass_llllrrrrrrrlrlllrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7ff8703e80fd0e1f31e71ce1b0766366cb073a39b00f98763b300ff0c3b1f1c60f473a07d0e3ce8e9b0d878f0cd69ac6b1b21b36663966a87635a36680
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7f43e07b1e706e6366b073b0db1b407a6d86d8d61ce8e60f1ce1e386cd358d9b0d9b1b01e63ce8e6360ecc6cd9603f87c0778636738e63981ec3a6d81e3a6d83c738366c6c9b3346b6358d9a0ec726b31b4d8d9a1ad359a0da6c6cd1cd361acd63661acd8d935a83666cd8d8d91cd3634d6661acd35a03d874db078f078e3366c6c6c8e66c69b330d669ad0d69ac6b06b998e66cb0d69ac3a6c6c3659ab1acd1acd1b3340
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ce39b1e33668371b61ab5a0e66cd1ce39a1acd359ac1ad359b0da0e676363668e6c730739a3c70d669acd81e3634d66c6a3669a6b30359ad1b1c9b53346b358d9a6c35ac36a635a69b1b20
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7b9e0f1cdb00fb0e9b60f1ce81f0f836c6cc6cd8d46d8d68d9b00fc73a1bc07c7870e6736358e680f61e70d9b41ec3cc6cd9a06e363936a668dc6e1ad61b4c6b4d4d8d906e34d96366d1b26ce390d69acd06cd9ac35a70d66c6cc366b1b361ad360d9672c6ccd3660e59ac6b34d61ad607b0ec6d83c7360e66ccd1ab361b34d61b34d6366c0d6b1b386b4d86d3636686cb358d9a6b0369b1b3473361b36358d986cd36364d69a80
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.r.l pass_llllrrrrrrrlrlllrllrlllrll pass_llllrrrrrrrlrlllrllrlllrlr
