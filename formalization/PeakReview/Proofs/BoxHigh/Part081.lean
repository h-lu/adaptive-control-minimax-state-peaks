module

public import PeakReview.Proofs.BoxHigh.Part080

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7950 leaves, numbered 627339 through 635288 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x74f3783703ce3c1b8e39a69bc39a03f1874dcdc3c039b1cf06adc9a86cd39ac6e4386ad9b438ea91e337878d91ba3780ddc1d35d078dd81ae2d3535ad1cd3c3a1b33903c6c6e1acd39b1b06cd358e6c73436b4d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x798d7c3b1b30f46ec03e8de0e6f301e8dd7037a0d71b26e2d1e6399b0d6b61b63803e7a1e0771c3c71bae0ee38738db0379874d6d37000de1e3647a37701cab5c72762c1cb394d71c9b330ea1ab4d4eb8738e1b33a43a8f2cd11cde60dc3b86e31ccda36474d6d0ecf06ce3603b1b31ad8d91bb0ece1ce381acd3659cb03a6b66c1d9e0dc71d41bcc3a6b9a73806b62e4e94f19ada1ada38734e70ea3b106cd8e3936b168e66da1b631b4dc368d90dcb3500
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f438f8e1e3366e46ec3a6ba01ccd9b1cdc0f8734737606abc727281d3cde60dc0f3d0f06e3c3a6bcc1e8d711be383cc7335cd000
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrll pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x78e8db13b168fc1f9c06e39394ecdc1b3e0ecc1b3c3a8d6cd1078e70e6723cfa0738e69d34e72073399cdc839b1ec3c6c87950356bc726a2ea4e5078e4e5c8f387335cda06b5cd839a7361d40db668b4d4395734f1b0ea8d6ae4d44db345a183e952cd0d572cd36c739a1d686b5a31ab659ca2e90e3ca93ca9618d5cab9a73874766274b0e3a93a9619d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrllrrl pass_llllrrrrrrllrlrrlrrlrlrlrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrllrl pass_llllrrrrrrllrlrrlrrlrlrlrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlll pass_llllrrrrrrllrlrrlrrlrlrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f0ce9ad5a1b58d9b06ec39b03a6b61d8d687a39c1ab363668d66c35a6c6cd03d1ce1ce1ad36366c39b1ac1acd8d9a39a6c3669b1b36037370f0738f0e69b1b36078f0d9b1b34366c6cc6cd3503669a6ac6b361b34d61b34d6366c1b36358d66c359b1b306cd36366c366c6b0d9a6b1acd81b36358d66c3596cd0d66c6cd1ab50736358d9b0d99b1b360d66c6cd1b34d43669a9b3346acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fc383cc6b747361cf00f61d8e6e39b00e7a1e1dc63719b36366835b2e61cd34d5839b5874d6c07c6399b34d0d7331acd83761d35a0d9b1cd1b34d46ccd3586b363661acd8d9a359b01bb0e9ac39b83599b31ad1b4d8d9a0d9b1ad1acd87363661b34d8d9a6c06cf1b87360e6e1b61b363668e69b039b1cd8734d8d9b06cd8d9b0d9b1b300
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6f43c3738e1b8cd9b1b306b669a3969ac1cdac3a6b40ee31e33669a1ad6359b073b0e9ac1b34d4d5a3566c366c6b0d9b1ac6cd80dd874d61e3706b363668d66c366c6cd06cd358d9b0e6c6b0d9b1ac6ccd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x72dc7361cd8371cc7386cd36366c0e71c6cd8d9a1b363663669a83e31ccd9a686b58d66c0d9b1ac6cd86b36366c1b363668d9a6a1b34d4d99a3566c1b36398d99a3566c359b1ad0359b1b361b363661b34d4d5a1b334d6366c1b334d58d9b0d9a6b06ccd4d8d98d9a6a3669ac6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x78f60f835ab46b361b363587635a366c0eb1b361b34d874d6366c1b334d9a366c6cc0e9ac7361b8e61b363663669b06cd8d6359b0d66c6cd80d6e39a39b078d8e70d99b1b360738f0d9b1b343669b31b3340d66c726b346b3636686b4d66b06b4d66c361b336366c359ad0d66b1c1b34d8d66c359b1b34366c6cd1acd43669a9ab1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cfa39b5837a03bc3c1f0ce9ad1b361b8e680fc61d37363c03e61d3733073741e3366c734366c7346b4d439a69ab1acd83ac6b361ad8d6072d9a730d9a69ab0d66c6cd0ec6cd86b4d8359a6c6c9b3346cd358d9b01d8d9b0d69ac371cd83669ac6cd86cd8d9835a6c6cd1b363586cd358d66c078ce6d1cd86e360e71cd878d86cd8d63666c0f1b1b86cd36366c1acd8d9a3669b300
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrlrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ff4383e31ae6c73473603d1f38e00fa39e71c0f81be60f8378d8e707363c366c6cd06e33669a8d99a6ac1e4d6ac36c6cd00fe861d35bb0e9b0e6e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrlrll pass_llllrrrrrrllrlrrlrrlrlrlrlrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f0cfd0c72f31addc61d35cd3981e37406f1ba1b839ba1e1d98d66c35b1b3439b473601ee30e9af1b1ce006bdc61d35e370e701e3740f9874dcd8f01cf41e339b47361e360dc7361e361acd8d9a3669b03c6c6e1b34d8d9b07336366c366c6cc0f38c6e3366c6cd06b669a399a6ac01cf8dd0f03e31e339b5874d6878dc00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrlrl pass_llllrrrrrrllrlrrlrrlrlrlrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrll pass_llllrrrrrrllrlrrlrrlrlrlrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ab55b34d871d5272c38ea4ea963666c6b46cd8d986b2d69a1b34d8d66c36c86ad938da61b336366c366c6cd0d9b1b31b33436669b1ace074b34d96a71b31b341ab668e3a4d63566b1b361b3360f2cd06cd36399b1ac36c8d5ad3460
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e6c7839c71b363660f19ab46acd83a6b58763668365b346d1ab53873361acd6366c3666c0d9a6a6ad1acd86ccd61b3635a359b06ccd8d6359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7f0c3a6bc6c73603c7e303e871d8d9b0d66c39b1cd81d8d6366c39c734359b1b346cd8d81ce39a39b0d9a6c6b360d9a6c6cd86cb6681af1b1ce0e6c6e1acd8d9a0dc66cd8d986cd35356035cd8e6c3c6c1e398dc3669b1b360736370d66c6cd0d9b1b346cd35079c783c71b34d4399b3346b3606cd8d98d99b0d9a6c6cd8359b1b361ad3660d9b1b31ab51ab4d8366c6cd1b34d46ccd3586b3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd7236c6c3666c366cd366c1cd8e6c356b306b98e36a60e59a9b53398d6836c99c9ad1accd9b0da8d5b270e66c1b59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73e0d9d8d9d0d9a0dc73b0db1ac1b969a0dc7363686d6686ad9a6c383e1c7635ac371b30e9b46cd81cec3a6c3c7360d9b1a9b346b3636681ce39b0f1cd0d9a6c6cd8d8366c6b1b3361accd9b00ea9669acce4d68d9a6c6cd836b4d0d5acd61c356b31c7520
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ecf1ce03b61b8d9cd3603f1cec1bd01f1e1f03e1c73635a3a6c6cd803678e6c1b5a686b71c9ac386b69a38ea47b0e6c3d1cec0d99cc6b46cda35a70e66c0d9b46ce1ccd86d8d9b0d9c6b06b34d99cc6b40d9a6b1ce635a1b2d661acd3669b0da80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ada357270e66c3b1ccd721ace60d9a6c6ccd8d60da99cc6b46cb4e36636686b2d69a0
  decide +kernel
