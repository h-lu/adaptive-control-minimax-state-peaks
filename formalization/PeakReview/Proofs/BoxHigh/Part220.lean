module

public import PeakReview.Proofs.BoxHigh.Part219

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7597 leaves, numbered 1703497 through 1711093 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrrlrllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1fdb076e0dc6e6a07bc760f1d3cc03ec3c6d83d1d8db01f60f835b86ce86ce3661b6366c366c6b4003fe39d83c7380f8e743c7381f0e3b1b46cd873636603de1c1e63673363400
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r pass_llllrrrrrrrlrllrllllrrl pass_llllrrrrrrrlrllrllllrrr

theorem pass_llllrrrrrrrlrllrllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r pass_llllrrrrrrrlrllrllllrl pass_llllrrrrrrrlrllrllllrr

theorem pass_llllrrrrrrrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l pass_llllrrrrrrrlrllrlllll pass_llllrrrrrrrlrllrllllr

theorem pass_llllrrrrrrrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f0fb700da6a6e36e0db8750db874758839c6b476f0371ae6b037c1ada6a1b99ac381ab6cd1726a0f1a72e479f0f1c839bc6e06d69ca0dc78e6c1ad9a686d371c9ad0e06b72b45a46ad78d3961d1d49d5288
  decide +kernel

theorem pass_llllrrrrrrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l pass_llllrrrrrrrlrllrllll pass_llllrrrrrrrlrllrlllr

theorem pass_llllrrrrrrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7cfb803f83f3c7360073ef8039e1ce391df80df073c7339039f06d3c7386cd06ce6e1b398372c803ff83ec01fec1f001ff0e6c3d1cdb007de180fcc1f41fb81f603e87c1dc39b8366ce6c1ce36b03b1adb1b06ce69a366ac03e1f076366d0d9b0ec6b586b3607636c36c6cc39d1cd835a6c6d31a9b36358d680fd0e1cce9b61b4d6878d81b39c731cc3719b33636400
  decide +kernel

theorem pass_llllrrrrrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l pass_llllrrrrrrrlrllrlll pass_llllrrrrrrrlrllrllr

theorem pass_llllrrrrrrrlrllrlrllllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f1da0f63ac0e78e3c6d06e3c7360d9a66cd306ccd698733c6d1cd8da0f61cd878e1b334cd6690d99ad20fc373607c3e0ec6c6cd1d8d6c36681b4e5c8e699ccc6b41f1e18d9d36363983672d1b33581ce6358dc6cc6b0d65ac8d9a5b3498d68db1ac6b1ccd86b2d91acd2d931a839b19cd899ad2d6930
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e760f4ec0d9b61b8ea1b33661b39c78d8371e386b2d6983666b4c0ee1b35cd81b368da707678f039f07363639b1ad03672e472e63681b6633a4d4da69b36361ab646cb5931a839b1a73631aa9ad2d6930
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.l pass_llllrrrrrrrlrllrlrllllll pass_llllrrrrrrrlrllrlrlllllr

theorem pass_llllrrrrrrrlrllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7f60fb00fc3e07c3e0e6d86b4736c35a03fb07d01f87c0f867635b0d68e9b46d00
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l pass_llllrrrrrrrlrllrlrlllll pass_llllrrrrrrrlrllrlrllllr

theorem pass_llllrrrrrrrlrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f61e36c1ec3a6b601f19e23c678c6cd2d6907f0ec7360f9c1d8d9b00f8bc478cf18d696b480
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.l pass_llllrrrrrrrlrllrlrllll pass_llllrrrrrrrlrllrlrlllr

theorem pass_llllrrrrrrrlrllrlrllrlllllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7c78de3701e3b1b6680fce06e76079c783c71b3636683c71b363661cd3536660de31ccd586cd636680f1e36c1e39c1cda73439a6cb43969c6cc366b1b346b4d81e6366b0d9b1ad0da6b46cc3566b1b386cd1ad363580
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllrllllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1fc7361bc07678399b4d39a6c07e30e9bc6c73803f870798d738da3c73601e8fc71e01f0f836731b34763670d9b03c7386cd87636c371b306cd36366731ad039a6c738da1b2d661accd9a6c36a0d74db0e6b0f1b81e8e6c3c6c3669ac6cd1b363581e363c35a69ccd83669b1b361b2d9803d1cec1b9d81b368d7270e66c372e1b3c35a86cce606b6738366e1ab643671b4c3e38733669cc1b36a359c0da99cc6b46cb64e36a636680
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllrllllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.l.l pass_llllrrrrrrrlrllrlrllrlllllll pass_llllrrrrrrrlrllrlrllrllllllr

theorem pass_llllrrrrrrrlrllrlrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1fec1f600ff4380
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllrlllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.l pass_llllrrrrrrrlrllrlrllrllllll pass_llllrrrrrrrlrllrlrllrlllllr

theorem pass_llllrrrrrrrlrllrlrllrllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e61d8fb0e9ac3c736c01ec3cf81f61d8d9ad41f30ec6b400
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l pass_llllrrrrrrrlrllrlrllrlllll pass_llllrrrrrrrlrllrlrllrllllr

theorem pass_llllrrrrrrrlrllrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ffdc3b8f1ce01ec7c7386e007d8736c1e8e767803ec1f6076e0dc72d98366c6d30f8e37073366c6cd073356c8e669b401f9e60fa03f98387c33cc6ce6686b58d9b073b0e9ac003fa3a6f1b86e0373ce000
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l pass_llllrrrrrrrlrllrlrllrllll pass_llllrrrrrrrlrllrlrllrlllr

theorem pass_llllrrrrrrrlrllrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fdc0ff0f1ce0f9f1e01d9e39b80e7c1b3c73873390003f0ec76e03f87e01e7c0f38e6c39d8736007dc0fe70f3b003b86e3a1b70e8dcd11f878e707cf1c0ec6cd7203e1e36c1ee0ec6cd9e380738e4e58e7c1cd39b1ac1cd8e6c6cd0dacd06b98da35b2700f1cd87c39b81b34d63671b31b341b8e63668e6c6cd86ccd8355ccd35800
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l pass_llllrrrrrrrlrllrlrllrlll pass_llllrrrrrrrlrllrlrllrllr

theorem pass_llllrrrrrrrlrllrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l pass_llllrrrrrrrlrllrlrllrll pass_llllrrrrrrrlrllrlrllrlr

theorem pass_llllrrrrrrrlrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.r pass_llllrrrrrrrlrllrlrllrl pass_llllrrrrrrrlrllrlrllrr

theorem pass_llllrrrrrrrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.l pass_llllrrrrrrrlrllrlrlll pass_llllrrrrrrrlrllrlrllr

theorem pass_llllrrrrrrrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ee3dc1db0dc6da00ef1cc3e6e6c07678c3678c6cd9a406f1ce0f7c079c371b639b1b40369cb1bcf03734e5839ccdc721d4369cd8d87546d6480
  decide +kernel

theorem pass_llllrrrrrrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l pass_llllrrrrrrrlrllrlrll pass_llllrrrrrrrlrllrlrlr

theorem pass_llllrrrrrrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r pass_llllrrrrrrrlrllrlrl pass_llllrrrrrrrlrllrlrr

theorem pass_llllrrrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l pass_llllrrrrrrrlrllrll pass_llllrrrrrrrlrllrlr

theorem pass_llllrrrrrrrlrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7e7e00ff1d83d8f3800ef18f8763981cde0d9a6cd606ec783e1dc39b60399a72c6e36364db1c720d9cb1e39366686ad9a07c761e70d9b0770f383b6378d0738d9ad00de3b07c3b1cdc0738d3658d9b46c9ada38e40f61e6e0dc6d39a07cdc0ef1e0f87636e01cf8366b1e34d99a01cdc356b435b470d9a6cd61b46cc3731e3b1b81acd3659cb0734d9ac3687334d96366c6c9ada38e435a6b34359ad1b01cdc36639c6c6c8d9b36c1ce361b636c35ad0dac703966c6d3339600
  decide +kernel

theorem pass_llllrrrrrrrlrllrrllllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1fdc0fcf800ff63b81f3879b9800ffe0f81dd8d87b0ec6b600fe18fb0e9b43c7360007cfc06e36c739a073ec0f1c6cd8d91dc39b0dc6cda1b6380de31f0ee1cc1acd3659cb01fb07e700e7e073c39b1b23b1cd86cd9b4371c03ee07e6079b8371b36839b9e06cd639a6cb06d39b0dac0ef1c3c73681cde0d9ac734d606e70de0db1a9b346cd8d9a0e66cd1ce361ad359b0078ec3673706e360ee1e706cdb1ce0e71acd680dc71c9b4cd1b4db0dac3698d69b346c6c800
  decide +kernel

theorem pass_llllrrrrrrrlrllrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7cfc03fc0fcf3b001f1d8736c371c1dc39cd8371b639cd07370d6b400
  decide +kernel

theorem pass_llllrrrrrrrlrllrrllllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l pass_llllrrrrrrrlrllrrllllrll pass_llllrrrrrrrlrllrrllllrlr

theorem pass_llllrrrrrrrlrllrrllllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r pass_llllrrrrrrrlrllrrllllrl pass_llllrrrrrrrlrllrrllllrr

theorem pass_llllrrrrrrrlrllrrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l pass_llllrrrrrrrlrllrrlllll pass_llllrrrrrrrlrllrrllllr

theorem pass_llllrrrrrrrlrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1fb0ee1e6e03dc1e7e03bc63e1d8e7000
  decide +kernel

theorem pass_llllrrrrrrrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l pass_llllrrrrrrrlrllrrllll pass_llllrrrrrrrlrllrrlllr

theorem pass_llllrrrrrrrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7be0f1d8ee00ef0f70770edc01f0fb80e69ac76e0dc6b6836e1d46b9a300
  decide +kernel

theorem pass_llllrrrrrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l pass_llllrrrrrrrlrllrrlll pass_llllrrrrrrrlrllrrllr

theorem pass_llllrrrrrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrrlrllrrll pass_llllrrrrrrrlrllrrlr

theorem pass_llllrrrrrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r pass_llllrrrrrrrlrllrrl pass_llllrrrrrrrlrllrrr

theorem pass_llllrrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrrlrllrl pass_llllrrrrrrrlrllrr

theorem pass_llllrrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrrlrlll pass_llllrrrrrrrlrllr

theorem pass_llllrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrrlrll pass_llllrrrrrrrlrlr

theorem pass_llllrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1fff07d803fd83ec001ffd83ec01f9800
  decide +kernel

theorem pass_llllrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r pass_llllrrrrrrrlrl pass_llllrrrrrrrlrr

theorem pass_llllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l pass_llllrrrrrrrll pass_llllrrrrrrrlr

theorem pass_llllrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7f87e00ff0e03e1cde079b60f8db039b2e46d8d9c3666a0dce391e370d9a6a1ae541fb07e603f07d81f0e786e30ef81b8e6d9a06ce67236726ad403cda1c6cd8d9b0d4d69b311d8d9b0d63a6b468da6696a80f7073e0f8e47c369b303c6e9b06b9a6a07bc783f0763673c403e1c78ec3668e9d187c398f18d9b1b25acd206e38db135cb4d458ddc39c1ef80ecd8734d73481b394e6e686d686e6a26ad52d06d394dc6dac1cdb0e86d39933aa43aa1b34d4b59a4cd40
  decide +kernel

theorem pass_llllrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x79f7e003f0f1ce83d9f0f1cda01dc7c3b86e3a0367c3c736c0734e746d89b62e400
  decide +kernel

theorem pass_llllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.r pass_llllrrrrrrrrl pass_llllrrrrrrrrr

theorem pass_llllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r pass_llllrrrrrrrl pass_llllrrrrrrrr

theorem pass_llllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r pass_llllrrrrrrl pass_llllrrrrrrr

theorem pass_llllrrrrr : high.l.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r pass_llllrrrrrl pass_llllrrrrrr

theorem pass_llllrrrr : high.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r pass_llllrrrrl pass_llllrrrrr

theorem pass_llllrrr : high.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r pass_llllrrrl pass_llllrrrr

theorem pass_llllrr : high.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r pass_llllrrl pass_llllrrr

theorem pass_llllr : high.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r pass_llllrl pass_llllrr

theorem pass_llll : high.l.l.l.l.ok :=
  Task.join high.l.l.l.l pass_lllll pass_llllr

theorem pass_lllrl : high.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1aaaaa
  decide +kernel

theorem pass_lllrrl : high.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b38d6399b1b334365acc3596cd346d0d572c9b1b30db346c6d361b38d986cd8d637361b46d6386d38e60d99ccd350d667334d46d435569ac1b34d36669a1b334d36a669a8d5a86cab50d99b31a9b3348
  decide +kernel

theorem pass_lllrrrl : high.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e636356a68d5a8d69a6b499ab54c4
  decide +kernel

theorem pass_lllrrrrlll : high.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b2cb952
  decide +kernel

theorem pass_lllrrrrllrl : high.l.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1c
  decide +kernel
