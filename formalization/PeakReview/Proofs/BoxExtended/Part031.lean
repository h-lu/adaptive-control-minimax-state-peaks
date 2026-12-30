module

public import PeakReview.Proofs.BoxExtended.Part030

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7819 leaves, numbered 240230 through 248048 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrlllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cd69bd13359ac6b3587670ecc1e2874e66b358d9b0eb1d60c1d99d68eb43ad1d6830ebad1e1e89818d667a58cd66c6ce1b38d98d9c6c1ce393a761d380e672ce58d72c0e99b2e4d71c7235cb06da703a59b19b336366c366c70d6c6b61ad8ec0e9d1e1e886b97272c6cd06ccd6c71c9d38e91a3ad340e9d1d3a1d3a8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlllrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1afa263e9630ec7a60d7a3d0a6ba761d274e8c61d4f4b34c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlllrrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d9b18ea3acc4ea74748d366c69b1b36361ad336366c1b3a4cd8da6c6e0d99b1ccd81ad35b0e9ad83ad1e80d69a6ce38d71c366c71d8e0ec71d89d8ba40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlllrrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x79c738738e7070f2ce58e83ce339c631d69c0f38e70e71e0c79672c6b07c6698eb303a747a1e88d9ad35a1d3a3a741b1b6359ab50d86cd69a8e58d8db1ad86c1ad35a35a6b43a536356a6b4d46cb64d9c721b835a6b46b4e869b1b356366c3701ad3699b0d69ccd83ab661d6c03b31749d4b1b3473638d9c3671b38369ad1b86cd86cd8dc35b0399b61ad86b63b06b3369a3b0d6cc7600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlllrrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.r.l pass_llrlllllrrrlrllrllllrlllrrllrll pass_llrlllllrrrlrllrllllrlllrrllrlr

theorem pass_llrlllllrrrlrllrllllrlllrrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1d2cf4c761e63a0e3666cc6ccd61cec38dd1c39c71b8e074e3a70d6c6b61ad8d6c0374e8e919b34d9a3666cc6ccd839c726b63b0d6c700d74e8e9d066ccd6359b0e671b387338d983a71d386b635b0d69d807633666c9b33636472cec71c80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlllrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.r pass_llrlllllrrrlrllrllllrlllrrllrl pass_llrlllllrrrlrllrllllrlllrrllrr

theorem pass_llrlllllrrrlrllrllllrlllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.l pass_llrlllllrrrlrllrllllrlllrrlll pass_llrlllllrrrlrllrllllrlllrrllr

theorem pass_llrlllllrrrlrllrllllrlllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ccf4638
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l pass_llrlllllrrrlrllrllllrlllrrll pass_llrlllllrrrlrllrllllrlllrrlr

theorem pass_llrlllllrrrlrllrllllrlllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cd69d3a3a743e61ec0cd66cc6b3661d9c3b381e3c21ad39c67a3d066b366359b30ece1d9c0f1e107d47a87a3d0675a3ad0eb475a0c3ea3d0f44ceb475a1d68eb41818
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r pass_llrlllllrrrlrllrllllrlllrrl pass_llrlllllrrrlrllrllllrlllrrr

theorem pass_llrlllllrrrlrllrllllrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r pass_llrlllllrrrlrllrllllrlllrl pass_llrlllllrrrlrllrllllrlllrr

theorem pass_llrlllllrrrlrllrllllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l pass_llrlllllrrrlrllrllllrllll pass_llrlllllrrrlrllrllllrlllr

theorem pass_llrlllllrrrlrllrllllrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6b3a6d1d3b06d368ece1dc073c366e06ae9d14e7873c19e8a6b4d68e9d0ece1d610f4e8a7c3c334d69ad1d3a1d63b082365ac6e38e9c6e0f1c6e3839789b1d2c9ab5a356a369c7386ce361ce39c07334d99cb9396072cd35356a6ac6e38e4d0d5b3581e53b343a9d00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cdc786e37079c1ab5365f0f6826ad4cf31da610d5d3a29cb9c33d687a135a6b47a1da70ece0823e3c31cb93ce0d7c8e3dc91ec0de0733c9c74e1b6638ec706cdc36738077270dccd8e66c39738e01cced91e8766a3a1a36a6c6d5938ec70da9c6ce0d9ce1b36035b31b399b1b386ce3901b7c23a7972436b46dcb200
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.l pass_llrlllllrrrlrllrllllrllrll pass_llrlllllrrrlrllrllllrllrlr

theorem pass_llrlllllrrrlrllrllllrllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cbc4d788e9d8673a30e66c73398738d8ec71ce06cd9723969d8e3c436b4d4d69ad0366d1b66c0d6c6b961b566ad41ccdb0397272f1c1d8e3b13b1d1d21b56a399c9ccd1b8ce63666c073635a36c6acd972072ce5c8d9a36ad46cd364e671b20d99b35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e3c3c4d8ec71e386d8e3b1c1b6c38ec70db1e1e6c381ad363674e8e9d03671ce39c1ce39c39d873b01cd69ad1cce4e67203669ce9d1d3a0733c7839c67c3c0e6b4d68e67272d00f16674e8e9d0c738e70e7873c0e761ec1ec3d0366b4d6873398e6730d66ce1acd9c01b33a7474e8639c73873c3c1e8f0f446cd69ad0e6731b3986b3670d66ce000
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.l pass_llrlllllrrrlrllrllllrllrrll pass_llrlllllrrrlrllrllllrllrrlr

theorem pass_llrlllllrrrlrllrllllrllrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x738f1e1d3c1cf60e9e0396cc72dc706cf1c7387c370f86e036b4d68d69ad0372e4e5e381b66ad680e71ce39c3b1b8763c06d69ad1ad35a06cd9cb90db35a6a0367b0f0f9b06ec0f707876cd837601b8e67273391e3398dc67301b978e1cbc60dad3968e66c733601b3723b686e1db0ec1db360dd83cda1d80db51cce4e6723719cc6e33980d9e2d3961b3969a9ccd8d9b000
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f0de0d8e71cc7638e61ce370ec71ce06f0f1e0f1e1e3c0e74e8e9d0366e478f0f1e0ec7c1d8ee01cd69ad1cce4e67203678f078f0f11ce9d1d3a06b6397383c7878e1d8ec3c76039ad35a399c9cce403c7878f0673a7431b93723b1db0763b6074ed83a76c0366ad473398e6730d66cc6b36601e3c3c7833a7474e8639c73878e3c70763b0e9d83a76c1d3b01b35a6b4399cc733986b3670d66ce000
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrllrrrl pass_llrlllllrrrlrllrllllrllrrrr

theorem pass_llrlllllrrrlrllrllllrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r pass_llrlllllrrrlrllrllllrllrrl pass_llrlllllrrrlrllrllllrllrrr

theorem pass_llrlllllrrrlrllrllllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r pass_llrlllllrrrlrllrllllrllrl pass_llrlllllrrrlrllrllllrllrr

theorem pass_llrlllllrrrlrllrllllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l pass_llrlllllrrrlrllrllllrlll pass_llrlllllrrrlrllrllllrllr

theorem pass_llrlllllrrrlrllrllllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x78f0f87839c73c0e9d1d3cc18
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrllllrll pass_llrlllllrrrlrllrllllrlr

theorem pass_llrlllllrrrlrllrllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f0f0cd35a6ce67386ce39c1b39c359b36075a3ad0eb475a01ad36738d9c371b38359b361ad366c0eb475a1d68f401dd8ec28ebb47685075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r pass_llrlllllrrrlrllrllllrl pass_llrlllllrrrlrllrllllrr

theorem pass_llrlllllrrrlrllrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l pass_llrlllllrrrlrllrlllll pass_llrlllllrrrlrllrllllr

theorem pass_llrlllllrrrlrllrlllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x73a39d0f1e1e3c0d74e8e9d0366b66c3678e39c06bb1d606ceb1b960d7381ace3969ad1cce6399cc1adc370dc78399b74e06cdb606cdb98366e803cb1d1acd8e5c9cb43c71ce1b370d70d6c700e66b4d6399cc6cd8371c78e1adc35b83b1b601d3359ab1cb93c5c806e98da369b43674e8e9d0db1af2c61d8f3031b35e63a3a4706ce9674ec3a7418d9e96300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e3c3e1e0f16369b61d36c1d68eb419e2b4d5a966c39c569ab4b360eb475a0f1e11ad9a6b4d68738e70f1b873c01d3b0e9d83d1e8339569ad2cd86ad3566c1d68eb41e28d6cd9b0e59ce39c01af1e1e3c18d6ce6366c36731cd83a6b61d35b075b0f600d78f0f1e0c739b1cc73639c1cec39d83d87b001b4df44c369b43af47a1475a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrll pass_llrlllllrrrlrllrlllrlr

theorem pass_llrlllllrrrlrllrlllrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b6763a3a7418f9630dba5d231b98399ae637630d731e60d738a733666cc6b358d66b06f1e01ae716367334d66c6b360f880de8f406cec74763a1ad66cd3661e5c835b5a3835ad99cc3b06bb181ba747481b3b1d874e86b958d6b3671ce0c35b1ad738e6181c3674e8e935b5a31e61e98ec0f4b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccd69ad35a1ce39c371b86e3700d9b63678e39c0366b359ac399c9b8f0f1c06cdad1b9c7203786f06b1cb4e5c8e66c73398366d86cf06cdb0d9e06cd8f19e3c0db3a740dc6b9c7381b66ad40db1af1e06d9ad35a0758f38e436cd5a801ce374e39c0da9b646ce370d71b839d86db06cf0738db60d9b801b3c7836397272d1cce6399cc1b36c3678366e1ae0d9f11b66b4d681d8ec36b56a0738db3a740e71b6ad400dcb9c1e586ad68e669ccd0dc6e1b8e1b36d8366e0d9b86cf000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrlll pass_llrlllllrrrlrllrlllrrllr

theorem pass_llrlllllrrrlrllrlllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e37439c7383969d8e3a740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrll pass_llrlllllrrrlrllrlllrrlr
