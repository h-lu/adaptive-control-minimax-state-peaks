module

public import PeakReview.Proofs.BoxHigh.Part184

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7926 leaves, numbered 1433162 through 1441087 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ec3b1b9ba1e39c0379e079e0d9e39a366c03c7873368ec69b3506cf1a3761d8e43572b41bb0ec6c3747360d966a6b4d60d726ac6b34d61c1f0f83a731b34734d60dd1cd8738da1acd4d66839c6d1ccd86b34d91acd8d98d580dcdc3c73a07c39bc0d9ca78d935606f0e6e0ec6c9b3347358d9a0e7874d473636686b359a06cf1ce1b8e6839b87361cd35a3669b039b87361cd363668734d6366c3669a81ab4e59a8b936a58d669ac6b361b51ab526cb3340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x78f0e771cd81dc73780f1e1b34da6b01e373639bb00dcdd839b81e3e0ec69ad1d358d9a00dd87637363c7301bcf03cf073c7386e39b0078f0d5ad0d69b344d9b1b3721c6d48f1f06cd4e726cb06cd8e6736436a1b8e9b239c7360d5acd0d9669ab4d6180
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrlllrllrrllrrlrrl pass_llllrrrrrrllrrrlrlllrllrrllrrlrrr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrlllrllrrllrrlrl pass_llllrrrrrrllrrrlrlllrllrrllrrlrr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrrlrlllrllrrllrrll pass_llllrrrrrrllrrrlrlllrllrrllrrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x79b1cd83c78734d8d9a0f1e1b34d46cd8d93560dcd391e363561b34d3660d9b1b26ac6cb346ccd86b33635a0d9b1b361b34d46b34d4d86acd3586cb34d636686ad358d66c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78f1e6e1cd80dd876373639a039e1ce8e6b0e71cd078e70dc7360d969ac6cd36078e70dc6d0d9a6c6b3439a6b1acd86b4d41e3c39a6b1b34371b1b361b34d4366c6cd1ab1b2cd03cdd0e6e078f0ec6c6cd1cd8d6078f0e6c6b46d360dc7346cd86b363641b9b1cd83c6e1b4d8d9a0f1b86cd351b34d4d6074d4d9a3669ac36a35a6cd1359a6a71b2359a6c9ac6acc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrlllrllrrllrrrlll pass_llllrrrrrrllrrrlrlllrllrrllrrrllr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f1f0371b3c6c8e78763640dc6ec3b1b30e7473581e39d83e1ce0d9726ac6ccd35a03f0db81e3c39d1cd873636681e3c39c734734d60dc7346cd86b4d8d9a039a6b1d8d93666c871ad5a272b4d5a6b0b91d366359a39b1ac35a6cd0d66a6b346359b1b26c6ac83c731e39d072b4d966a1b394e6c9b2c3876364d99a3a6b1b3436a356b3446ec3a6c371cd0d669ac6b360d9a9b346cd361ad43669ac6b346ac6cd35306ad95a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x737c7c03c73f0de00dcd366c1cd8e6c3873639bc0d5ab435a6d39611b367391bc3b1b20e6c78e7606b4d966a0e6ec1e39c1cb3658d99a9ad078d9365a3a6c9acd0da80f8f06cd69b341b8d9b1b3720e6c78e61b507e1be039e1ccd8f19cd903c78738ec6c8f1d1b3606f0ec6c37474d8395a6ad35806b5a2ce536729b936586726ad5a2c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrrlrlllrllrrllrrrlrl pass_llllrrrrrrllrrrlrlllrllrrllrrrlrr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrrlrlllrllrrllrrrll pass_llllrrrrrrllrrrlrlllrllrrllrrrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cef0e6ec03bc39bb01e3c39df0737601dbc1cdd03c7878dc369b23a6c6cd01d8dcdc39b80dcdc39b07c370e6c6b1b36003c6e6ee0737c7801b9bb81cde603e1f0770de3639b0373639a1cd8e68d9683e386cd9a6a1b356359a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrrlrlllrllrrllrrrl pass_llllrrrrrrllrrrlrlllrllrrllrrrr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrrlrlllrllrrllrrl pass_llllrrrrrrllrrrlrlllrllrrllrrr

theorem pass_llllrrrrrrllrrrlrlllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrrlrlllrllrrllrl pass_llllrrrrrrllrrrlrlllrllrrllrr

theorem pass_llllrrrrrrllrrrlrlllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrlllrllrrlll pass_llllrrrrrrllrrrlrlllrllrrllr

theorem pass_llllrrrrrrllrrrlrlllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7c7c0d9be3c0f8f06e3761d3986e39a039f86e07c6c3c71ccd8d40366f8f03e3c1cf0dc6c6c839e6874d9a07b0ec6e6c7340f61d8e6839c6e39a371b078e70f1b0d9a6b1ac878d8d9359636699a1e3354d9668d6680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x78e7c7c03c736f0e6e00e739f1e03c73e3601cde0e6ec0f8f06cdd1cd86e3681b8dc6d1b360e6c7361acd8d981f1b839e1b3636683c786cd351b34d935601cde0e6ec0f8f06e366c6cd073c3669a8e6c6c9ab07c68f1c6ac399a6cc0f1b9b1cd81b9b1cd0f1c6cb41d8dcd3436b1acd073639b0d9a6a3669a9b0d59a6b0d9669ac6cd01b37878dac1bb0ec6c0e6f3073741b9a68f19ab0d9a6b0da6b1acd039ba1e39c1b4d98d668d9a6b0763668d66c39b1ac359a6b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cf70770e78e7c780f1ceb006f8f03e3c1b378763686e8e6c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrrlrlllrllrrlrrll pass_llllrrrrrrllrrrlrlllrllrrlrrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x79e0e7b0ee1ce6f8f01e39f1e00379e079e0d9e39b6c7340dd87636b000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrlllrllrrlrrl pass_llllrrrrrrllrrrlrlllrllrrlrrr

theorem pass_llllrrrrrrllrrrlrlllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrlllrllrrlrl pass_llllrrrrrrllrrrlrlllrllrrlrr

theorem pass_llllrrrrrrllrrrlrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrlllrllrrll pass_llllrrrrrrllrrrlrlllrllrrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f1cef60e6e01e39e6c73403ec1f9e01df0737603c7878dcd8e4372c73343b1b46d3580f1e1d8dac369ac3a6c6cd06ec3b1cc371cd83669ac6cd1b34d80f370e6c1e3c3a6c6cd1cd341e38e69a6a39c6c6a6a80fb81f607787360f1e1d363668e69ac0f1e1cd358d91b8d8d935960f34d1e33546ccd41d8de39c3c6c0de398e6873639a39a69a83cc6ce586cd3560dd1cd86e361b34d63591b36358d64d961acd334d561b2cd353580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7c3b1b9a683761d8da0f1e1b34d46cd35361b2cd3586cd358d9a0dcd8e478e3658733635661b63598d66c1ab3358d9a3669b036b1b346b361b363586cd36359a1acd358d668d9a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1f86e0f1e1ce36366c0f1e1b3636686cd8d9a36583cd8e6878e365a1e33563566839a6b1b346cb1b34d4d1ab34d61ab34d636683c6d1b361acd3646b363663561b34d4d3661b34d4d3566359a1accd35a35a6c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e39f87c03c73b639b00d9bb0ec6c371cd81cdd0e6e0da6b1acd1b34d607370f1cc366c6b1acd839ac6cd1cd361acd3641b8dc6d1b360f1cc7361acd8d90e6c7346ccd46cd35340fc3e073c37474d61ce39a073c39c73473360f1ce1b8da1b34d8d6681dc7360f1e1ccd636683c786cd8d91b363668d581d8e68d9b0e6c6b4359a6b34359a6b1acd86c359b1b346ac6cb2369b1b346ac6cb4d1ab33580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrrrlrlllrllrrrlrlllrl pass_llllrrrrrrllrrrlrlllrllrrrlrlllrr

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrrlrlllrllrrrlrllll pass_llllrrrrrrllrrrlrlllrllrrrlrlllr

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cef839bb00edd839bb8078f0f1b9b1cd81b9b1cd83c786cd350770dcd390dcb1b4d3403c6e6f30737406e6ec1cdc0f86f0763668d9a6b0e9ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrrlrlllrllrrrlrlll pass_llllrrrrrrllrrrlrlllrllrrrlrllr

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7c3ec0f8f06cdf1e07c78366e8e6c371b406f8f03e3c1b8d9b1b3401b8df1e07c78366cd8d9a073e3c0f8d1ce35603c73e36c078f1e69a06cdc7346cd839b1cd86b4d8d9a0f1b1cd86cd351b36364d5839e1b34d4736364d58733534d601f87e039e1cf8da0ecd1e33560e75874d980f1e1ceb0ec6cc3c71b3607b0ec6d0dd1cd8399a6cc6b346b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrrlrlllrllrrrlrll pass_llllrrrrrrllrrrlrlllrllrrrlrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f87c0e7873f0f80fc3e073c39c7347336039dc736076c7360f1e1b36364039e1cfc3703e37078f0d9b1b20e79b1cd079a68e66b01f0f1b9b1cd80dd876372c0e787336366c1e368d9b0d669a87363668d963669a9a1e38d963669a9a35666b00
  decide +kernel
