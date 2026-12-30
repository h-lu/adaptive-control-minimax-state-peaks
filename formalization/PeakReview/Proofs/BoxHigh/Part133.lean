module

public import PeakReview.Proofs.BoxHigh.Part132

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7968 leaves, numbered 1031259 through 1039226 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7cd152ae6c78d87546ae69b09ab52d1b8da371cd0d65ac8d9a6c6cd3586c356a668754754ab596c9726a26ab5928
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8df1bc07c78371b2d9a073cdc39b80f363c6c1e3c369a6d3403c73b8e6e01f0ec7c731e3601bc399b47363683e1ce1bb0e6c1aae669a0f1b1b8da1ab51b4d35a68c3c7c1d398d9a39a6b06e8e6c371cd0d9a6b1acd06e368e66c356c8d69a6cd180f1ced07b83c6e5c81b8d8e5c98d68f1e1b1b2d931b341f1cd83c786cb6439c66b64c373639b078dc365b21ce68cd96c9836669a9ad4cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6dc73646f3c0f3c1ba80e6f81cdf1e01b2ad751cd39b09b39b0ba9039bc1cdd81aad9ae49ad07c39935748f387356c87335a60f2a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrrl pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrl pass_llllrrrrrrllrrllrlrrrrrllrrrllllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrrllllrl pass_llllrrrrrrllrrllrlrrrrrllrrrllllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrlllll pass_llllrrrrrrllrrllrlrrrrrllrrrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b2e4e535d9a1cd39b09cd39b0bb3442f668a93d4a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrllll pass_llllrrrrrrllrrllrlrrrrrllrrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cfc39bb803e3781cf0e71cd1e3636680ec79bcf01e39da01b9b878e703e1bd81d8dc636668eb1b31b334039b878e706ce4d63666cc6b41d8d9b0e668eb91e3c36a1b3360d56b4d0734d8e69ac363596b246ef03b1b837c7076366c0da66ad4c6b472e4cd598d6839cb6473639b0d5a86b933661b365a39a69a3599ac1ad34d69a0d9a6b1b334d61b1acb5a4c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7c37c0f3c1cde1cd1bb0e6c0739a6cd839b1e3986b2d641f873703c7878ed0e6c3b1cd6a1ccd980e78733639a6b06e39a371cd0d65ac80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrllrlll pass_llllrrrrrrllrrllrlrrrrrllrrrllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7f06f700e7873cdd839b80f370e7381e3e0e9cc6b347363580ec79ce1e3606f1cc7360f1b86d36366803c7878f363c7303734e6878dc365b20f3c1b9b1cd81b669b3439b1cd1b2c06ee0ef06f1b1b36037c781f1e0e6cd3640f87c1cd358e69b0738e68e66c3596c86cd3668e365b261b8e6c3669a8d9b1b31ab0d9a6a69b300
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7c7c0d9badc0eb7078e3a839fc1b77007e1cdc0e7873363b1b86cd00366ebc0eb1aea0e7c6e079b0de1ab501cddc780f878f3639b00e6751ae6c26b92ea46f0e669cd3583c6c6e39a1ab590e69b3466ad480
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrlll pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f0fc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrll pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e6f8f01e39df07379e000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrl pass_llllrrrrrrllrrllrlrrrrrllrrrllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrllrll pass_llllrrrrrrllrrllrlrrrrrllrrrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x79bb6073f1e00f1e1db0e7139c5e688f8f0733669ccde206b669b3720e6c737a07c5403c7875c39939979a23e3c1ad9a6cda07669cd0e6c73875406f34dc0ecdc1e38ea0df8781f1e0d9ccda371b403cd1573639b83ca8d5e8dc4d5a135734d175480
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrrllrl pass_llllrrrrrrllrrllrlrrrrrllrrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrlll pass_llllrrrrrrllrrllrlrrrrrllrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7b0f1b9720df1e079c39b2d903c7871b2d926b46e39b0d5a8da5b498d9a0dcd8f1b06e39b0d5b487363365b261cdc6c738da0f1b1f0e706b4d35a6839b1cd86c6cb64c1d4ab56a5a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x73c3e387669f0f181e69e360dc7c1d41de0df383b1b0de70763980de36371b41cf0e6e0e69a7334d00fc7079c36e368f61cd806f8fc03e3e06e3761ce61cf2e439b30073637b03b4d4372729dc337921369a9ccda17548e6ec1e377301ba8e69cd136968d9b2d91cd39a386b4cd07c7839b34d9a0e6b51cb930f8e6c1cf0e66c734d81bc356a39a6cd183a956cb593364d41cd8d68ec6cc6b4355ac8e669a6ccd36180
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrlrlll pass_llllrrrrrrllrrllrlrrrrrllrrrlrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78e3726a770f0f1ae68837878d91f3c0f3c1ecd01d734590de1e351f3c0f31e81d734546cb9394f668734e6c2734d8ba908
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrlrll pass_llllrrrrrrllrrllrlrrrrrllrrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cde6eb81bf1803e1e3737780f1cf8e7000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrrlrl pass_llllrrrrrrllrrllrlrrrrrllrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrll pass_llllrrrrrrllrrllrlrrrrrllrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e54ab69cd169b52c73639e30e36b44d9a9b936585c871b5272ad5ab459d4a2d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x739fb06dd803c73cdd0e6e00d9b36399b907398f87630da87c3c783d87636c0e55b2cd50da6e2c78d9365a1c1cf0ec71d8d91d8da366c0f61d8da1bb0e9b06cb353569ac0dd874d86e39b06ccd35a35a6c1b4d63668d9a6b0d5ac03e3ec06e3669ccda073c3c6736476370da6c83e1d8c6ec3b1b41ad3659a81dbb073703c787634d9a8e9b1b340f1e1d8d8d9b0e6c6b41ba39b0dc7343569ac6b3601ad36728b4da963726cb1b35366871b5a26b34d9a2e40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cde781f1e0d9ad36681be3e03f837b01b8d9b1d8cf1b200e6f8f01ce7f06dd801b36a35b44e69cd866d48d9ad366873639b0e1cf18f61d8d836ad0d69b39440
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrll pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6de1cdc46eb60ecf073380f46f41cdd9b806cb34e71726da2c0e6f60737c7c01b8b3399d4734e6c2734e6c2ea41f3439e139c5d48ee3c1ccdad06cd5b360e6c73c61c0f2a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrl pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrrllllll pass_llllrrrrrrllrrllrlrrrrrllrrrrlllllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c7c0e6cd399b9039b34e66d07363e1ce0f2a0fd836ec073c3b1e1d63991d8db0da6b01e3c3b1b1cd1d8d8d9a0f9876361ba39b06ccd358d669ac03a957a371365c8eb1b31b3343a8d5ab351355ad345c839b1e3c781e546ad9b2c26af46e26cb42f2a47b0ec7583d876360dc59ca6ccd4d683c6c9b2d1b4d9359a1b50db1b31acd1b3635a1ab6686acd4d66c21d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x737c7c039bf83ec00d75a1b4e6c2734e730ba91b3669ccda0e6c73986d43c731f0ec7606ad967286ce539b2732d0c0f8f06b6a1cd69b360e6c7361c1f1f80d9b34d9b0371ccdc8ec6763641e3c63d8763c0d5cad01cab56b459b52c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrlll pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cd8e6eb80ecb9350dc9ca75b0e7139976884dc9ca770d4d5e6885f34548
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrll pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f8f03e3c1b71cdc46ecf03cf06cea00df1e07c7c0d9bf0fc03f0dec06f0e66e4763b436b1b300e77b07374079bb073703c7876368d9ac3a6c6cd000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrl pass_llllrrrrrrllrrllrlrrrrrllrrrrllllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrrlllll pass_llllrrrrrrllrrllrlrrrrrllrrrrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x73c3e3c1b669b3607669b3d1b883c6c73781e5681f1e0db39b2378770d40dbb0f3c1ae0de781f1e0e6ad6807379c0e6f8f00e65a6d2c6e36d139a73617200fc781fa1e0d6cd8d9e36406f8f03e3c1b7875c3991bce0f8f06cda801cd8e6c38d6b44d9ca6e4dc585c8e6c737606b4d59ca1b394e6c9ab431d8d93666d23cf06e1cdad0da73610da8d69b4b39440
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrrllll pass_llllrrrrrrllrrllrlrrrrrllrrrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78f0dc9ca75e0e6750d9d1ae68837a1e8dc46f34dc0ecf07336cd01d5cd169a837a1e8dc46ecf03cf06bb34075cd169a1b8b9394e67668734f878c2734f1cc2ed35108
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrrrlll pass_llllrrrrrrllrrllrlrrrrrllrrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e39e6ee6073771f000f1e3cdf1e039bf0fc000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrrll pass_llllrrrrrrllrrllrlrrrrrllrrrrlr
