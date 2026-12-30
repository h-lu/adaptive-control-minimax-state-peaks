module

public import PeakReview.Proofs.BoxHigh.Part078

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7765 leaves, numbered 611673 through 619437 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x73e0e6d86e366b9076378f039e39b078db0d96cc03d8770d9b8e6c07ce0f8f0738e6c6cc06e39b1cd839b1cd86b3369a0dcd1b1ab64c3c786e36366c1cd8d9b0d9b1b341b363668d5a8d96a700e770763661e36cd839b1acc1b3366358dc9a6ad4c6a1b8d7235cc6c399a3c66cb46acd61b33436696cd20
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1f433b8f073365b341b368d7261d37363703ac733680f31ae6c6c78e681b5cc36786b641f3c383cc72d97301b4d8f1b0d5b2365ad346c3666c39b1e1b3369a1cd36371b0d5b21ab93366039d87361e8e6c1ccd36359b1ac1b336635a35b1acc6cd0d65ad20
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrllrrl pass_llllrrrrrrllrlrrlrrlrlrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrllrl pass_llllrrrrrrllrlrrlrrlrlrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlll pass_llllrrrrrrllrlrrlrrlrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccd8d9b0d5b2365a9b0da66c3999ab1acd86ccd60d9a6c6ccd8d60d599b31ad1ad3636686ab5a683596b4d1b1ab64c35a6b1b361cd8d61b36358d66c1b34d8d9b0d66c6cd06b363668d5a8d96a7036c9726a6b2d9a38d5a98d683669a6cd361d46b6689b2d1b36366365a3566c3599b07950
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6d68b9394d66a6b361b46d26b4d98e390
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b34d98da364d9b1a8d66c6cd1acd8359a6acd60d69acd61b4359a6cc6cd361ad36686b4d9a360d66c6cd1b34d86cd36359b06ccd8d9b0d69b306cd8d9a3669a8d99a6b036966cb1ad3668d8d9359c720d9672c6b4d4d8e4d9c686b5a0d9b1b31ad1ace1ace3646b363668d66c1cab599ac1acd359ac3a0d9b1b346cd351b3353561ab3636686b363668d66c1ab36366359a359b1b341acd8d6359a359b1b30d669acd81acd8d9a3669b0d9a6c6cd83666c6cd1ad3640
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlllrll pass_llllrrrrrrllrlrrlrrlrlrlrlllrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd8d6399b0d66c6cd8359b1b346cd350d9a6a6ac6acd8366c731b3346acd86cd8d60d9a6c9ab1ab386cd3586b36358d66c0d9a6a6ac6b386cd3586cd358d9b072cd63669ac0d9a6b1b361b363586cd36359b06cd358d66c356cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ccd358d9a6b0d66b4359ad1c359b1b34751b523666c6cd86cd8d986cd35361b334d6366c0e55ad38d36583966a6ccd3561d4365c9a9b33636687546b59a23666a6ac6b361b34d61b34d6366c1b34d4d9a366c6b06b34d9a3669ac35a6b3606cd8d6359b0d66c6cd0d9b1b346ad40e55ad359b0e364da96836b169ca6b4d9b0d8d9359a71c8750d6c9726a6cb536356636687546d969a88
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlllrrll pass_llllrrrrrrllrlrrlrrlrlrlrlllrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7a37c60e70d6e370e7078d8dc366c6b1b3606e3366c6cd0d9b1cd1b34d41d35b34d0dac6b36037363c1ce38d9b1b36073366c730d9a69ab074d73343ac6cd81cd36366c366c6cd0d9b1b31b33436669ac6cd839a69ab1acd86cd3580e9ae661d8d9b06e8dc1cd34d58d59b0d9a6b0d69ac6cd81acd63668d9a6c35a6c6cd0d9a6c6cd1b363580
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x738ce9ad61b636686e8e6c0e9b61d3586e39c1b36358d9b0d66c6cc0dc6e1ce1acd8d68e69b06cd8d6366c3666c6cd80dcd8f0738e39a6c6cd81ccd9b1cd0d9b1cc6ccd03566c6cc6cd86b3636686cd363669ac1acd8d63669b0d65b341acb668d8d5b261cd358d9b0d66c6cd0d9b1b346cd350d9a6a6ac6b3603669b1b361b363586cd8d6359b06cd36366c366c6cd06b363668d96a3669a9ac1b363668d9a6cc3669a9ab0d59b1b341acd3668ea356a4d968d99a6b1b346ccd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1acd8d9b0d6b436b1c3669a9b1b23669a9ab1ab361b34d60e59b1b33358359a6cb3586d43669a9b346cd8d61acd66c1ad359b0e0d9b1ac6b361acd8d9a1acd3663669b06cd358d66c35a6cd06ccd8d9b0d9b1b30d9a6a6ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce38e9ad86d8d61b8e6c0e9ad874d86e39c1b34d6366c366c6b0371ce1ce1b36358e66c1b34d6366c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdcf0e0f31ad9b1cc0f46f3039e1e1cd8d9a399b0736358d9b0d66c6cd81b3639b0d9b1b343669b31acd06b9b1cc39b1b1b3350d99ab1acd80dc6734d8d9b07336366c3669b341b36398d9a6a36669ac1b9a63999ab0d9b1b341acd8d9a36a36a63566c6c8d5a6b1b361b34d80dce387333561b358d9b074d6c3a6c1b334d6366c3669ac3669ac6cd81acd8d9a359b0d66c6cd0d669b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrll pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cdd0f0f38c6ccd9686b58d9b0736c3a6b03cc733586b636686e8e6c1ab363668d66c3669b1b340dd1d361e3706cd36366c366c6b06b363668e69b0d9a6c6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad9b1ce0d9b1ce1b36366839c71b34d46ccd3583cc733561b63668359b1b346ccd46cd353561ab38d986ad363668d9a6c0d9a6cc6ccd1ab361b363586b363668d66c1ace364d9a359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d35e8dd0e780f3c386e339b1cd1b360379874dce380dd1cda1cf072d6366c3669b0e9ac6cd81ad8d9a359b0e6c6cd0d666b1b34d6074d8d9a371b0d9b1ac6b360d9a6c6cd86cd8d9a078ce71b1cd8371b1cd86b36366839b1b86cd8d986cd3535603c6e1b86d358d9b0e6c7306d363668e6c6c359ac6b36073636366c359b1b360d66c6cd1b34d41ad9b1cd8366c7386cd8d9839c71b3351ab4d606b358d9a6c359ad0d6b470d9b1b31b46cc366c6cd1b34d46ccd361ab3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrll pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7718f19d37370f03e31e3399b1cd80dd1cecc035ba39dc60e781e379839c35cd8d873638d9a6a1ccd58d59b074d6c36c6b00e6e7870798d6e8e6c39b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlllrl pass_llllrrrrrrllrlrrlrrlrlrlrlllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrllll pass_llllrrrrrrllrlrrlrrlrlrlrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x752cd36a6726b1b2d69a3635b263668759a1ab99a6b0c6ad93390cf52a4
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x752cd356b4672752c72cd636b471a6d2c35ad0dac635a6cb358746c879586ad668c6ad5acd19c9d4b0cea438
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad6b5cb3517274a2e93a51749d28
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad5acd1c7526b0e3a93a96366c6cd1ab51b334d86cce61ab363668d66c1cb34d99b1ad06ce34d6359b1b343acd06b4d3669b0da8d5b3183d4ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d4b34e669ac6ad933698d9a1d661ab669b0c6b53390
  decide +kernel
