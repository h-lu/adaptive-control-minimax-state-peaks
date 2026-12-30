module

public import PeakReview.Proofs.BoxSmall.Part067

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7533 leaves, numbered 526971 through 534503 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllrrrrllllllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6e38e71c3c71bc3c0dc9b1b346ad4d96a3671b86e386d370f0d6c701b3371cb39606b4cd9ab1cb93c583cd81b3635a3671ccd86e38e71c1ccdb43b0d6c70d99b4d68761da3a03666cd8e59ac0d99b2e4d9c723c59d2c1da6c035a6b472d39721b56a6b4d6838dad5870db35a6a1c6da3836ad47339399c8dc678c6e33981b874d5a9ccd8d90e1b63969a9b336399c0dc39ad8700
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllllllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb4e5a399cc733983671cd69ad1ae4d720e1b38e6b4d68d69ad0706e9d0cd8d9ad35a1b398d9cc359b31acd981b8374e866c6cd69ad0d9cc6b986cd98d9b303700
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllllllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cdc367383b8770335cc6b91e63cc18dc7873a3c1b8e371e06b4ecc3a743a7661d21cb93968e6731cce60d9c736386ce36706cd8d69a6c35b1ccd80366d8735a1da3d066b935a3cc760c78e393c71d23a59a3969cb473398e66c1ae3670d670d69ad874f003c761e3c19d8ec3b1d831e38dc7839c6e383a7467a239c738738f18738f1c3671d8e06b4d699b0d69ad835a6ccd986b4d6c01e3d0f133ac758758eb063c5d272c69b38e63671b0d9c7386ce3703a6b61ce874d68f400
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllllllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e70ed83a760ee4dc86dab50763c0ec6d9b073b07670db535a6b40ec79b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllllllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.r.r pass_llrlllllrrrlrllrllrrrrllllllllrrrl pass_llrlllllrrrlrllrllrrrrllllllllrrrr

theorem pass_llrlllllrrrlrllrllrrrrllllllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.r pass_llrlllllrrrlrllrllrrrrllllllllrrl pass_llrlllllrrrlrllrllrrrrllllllllrrr

theorem pass_llrlllllrrrlrllrllrrrrllllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.r pass_llrlllllrrrlrllrllrrrrllllllllrl pass_llrlllllrrrlrllrllrrrrllllllllrr

theorem pass_llrlllllrrrlrllrllrrrrllllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l pass_llrlllllrrrlrllrllrrrrlllllllll pass_llrlllllrrrlrllrllrrrrllllllllr

theorem pass_llrlllllrrrlrllrllrrrrlllllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1db0e3c636d1c730db5356a1c76386d6c38f1c0d9a6c9b36364738cf11cd69d1d3a06b4d68dab35606ce58d39ac399b681b38e70e71e0cd9ad35a1d8f0f10d9b1ac6b56365c9b38e40d9a66cd346b366b4035ad351cce6399cc3666db0c6ccdc60399b1b2738d8dc706cdb0f0ec4d7368761d886d8e5c9cb478ce6399b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b2e670dc71ce38366c72e4f161b56a72d3506cd8db41b4d636b60d6c1b37239674b0db51ccd364d99b1cce0366735b035a6c6d3659cb06b6c036c733939723719cc6e33980
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b35a6b4399cc733986e38db61c371c6db0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x738e70e71ce0d9ce1b39c0eb475a1d68f40d69ad1ad35a1d63b0eb1d6039c71ce361b8e39c781accd9a3b60d6c760d6cc79b0763a06cd69ad0d99cc6cce61b38db470d9c6ce00e71ce1ace706ce70d9ae07a3c31ad335a6b43b1d8758ec06e38e4dc71c8ec5a74b0d9ad351cce6399b0d9c7386b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73398e6730e67387339835a6b61b4d6c1d9b0eb6036c6b4d68f31e603669b347338e66c1adc36c36c78399b61ad86b63c0735a6b47339399c80e66c6cd86cce6359cc1b4db0e6d83ad87a06d35a6b4798e81ab365c8ec71c9d8e390e6b4d4e5a72d00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l pass_llrlllllrrrlrllrllrrrrlllllllrrrrll pass_llrlllllrrrlrllrllrrrrlllllllrrrrlr

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7638e63b871cc3b871ce1d9b0e3b1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.r pass_llrlllllrrrlrllrllrrrrlllllllrrrrl pass_llrlllllrrrlrllrllrrrrlllllllrrrrr

theorem pass_llrlllllrrrlrllrllrrrrlllllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.r pass_llrlllllrrrlrllrllrrrrlllllllrrrl pass_llrlllllrrrlrllrllrrrrlllllllrrrr

theorem pass_llrlllllrrrlrllrllrrrrlllllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r pass_llrlllllrrrlrllrllrrrrlllllllrrl pass_llrlllllrrrlrllrllrrrrlllllllrrr

theorem pass_llrlllllrrrlrllrllrrrrlllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r pass_llrlllllrrrlrllrllrrrrlllllllrl pass_llrlllllrrrlrllrllrrrrlllllllrr

theorem pass_llrlllllrrrlrllrllrrrrlllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l pass_llrlllllrrrlrllrllrrrrllllllll pass_llrlllllrrrlrllrllrrrrlllllllr

theorem pass_llrlllllrrrlrllrllrrrrllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7638e70ee1c7383b87c1ce1d9b0f60ec780
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l pass_llrlllllrrrlrllrllrrrrlllllll pass_llrlllllrrrlrllrllrrrrllllllr

theorem pass_llrlllllrrrlrllrllrrrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e2dd870f16ec383667a38dd8783c5bb0e0d72e4e7873c0f886db91d81ad738e918f4c1ae71cf078e7068d6cd8d683cccd31d6601b3671e62e93b31606b9d6c1f06f4386ece0f43d8707a63a3a4ea7474835cb39635a06af17b0e1cbc707e198f38d0ea7660ea7661d3a036738e9674b035bcc3c3d1c3761e1e23a59d2c1ad9b1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l pass_llrlllllrrrlrllrllrrrrllllll pass_llrlllllrrrlrllrllrrrrlllllr

theorem pass_llrlllllrrrlrllrllrrrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ba747b038ecdb21c3674e8ec76071b56a6cb6683837c3c781b86e5c9cb9c0db56a06cec761e3b0370db38d9b0d9c6ce06dab500d69b38ec70d9c6d9e838359b6361acdb1c0f63b0b361ec76166c1d68eb40d5a9ad35a1e63cc3ac75806b4d9c6dd3a0e1b336e91c1acdd3a3a741c359ce96381ec7459b0eb360eb475a06cd69ad0f31e61d63ac01ad369b4d86b4da6c1e6c3b36075a3ad09ae4d723b31d983ac758435a6b4dec26c35a6b4d83b361d9cc0eb475a135c9ae4798f30758eb080
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7b0dd83bc787c06ee4d80f1bb076c3766c03a7c6ec1d8dd981cdc39e81f8ac3d83d1e8074f63b678e700ec79bc40e9df0c1d3ad03d1e87a2074f370e783c7c0f47a10e9e7a1cec1f0f60680
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r pass_llrlllllrrrlrllrllrrrrllllrl pass_llrlllllrrrlrllrllrrrrllllrr

theorem pass_llrlllllrrrlrllrllrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l pass_llrlllllrrrlrllrllrrrrlllll pass_llrlllllrrrlrllrllrrrrllllr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad68e5a72d0dad35a3969cb41c6d9ad35a0e1b5a6a6b4d6838db35a6b41c1b6a399cc73391b6c33718db619b8c0dc3672e4e5a399cc733981e0dab51cce4e67236c66e31b8cf181b878e5a72d1cce6399b0380
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cf1749e2c396c9cb9c1b39c7272e436b4d4d69ad036b1b5b0366b46d59ab06cdb03672ce586e366c6cd86ce6366c06d8dab39606cd8d635b1b2e4e71c835b368036c6e371e1e26db0f0ec40
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6f61c6ecc3c1e8e3761c0d9b91b978e1cb9c0dad35a35a72d03ce1d9b5039b8e371c371e1b8f01cd69ad1cb935a07966c36acd5a80f2e4dc87366c6ce61b39c3673807636d9396c81ad9e1b38738e703673398e6730e6738733980ecd86d96c9cce367000ecd86ce761e1d8ec37073b0f0e75b07c00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l pass_llrlllllrrrlrllrllrrrrlllrllllllrlll pass_llrlllllrrrlrllrllrrrrlllrllllllrllr

theorem pass_llrlllllrrrlrllrllrrrrlllrllllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b379c1e1cf2d360f606ec3c3766c1e039b1b6a6cb6438ec70dab53669a871db0e0dcb64e5b8e06db079c3c1b99b1cce1ce38e71c0db60ecd87803b9361ce71b1ce37078f0dc3b1c6e00e676b0e3cc4ed871d21b36c8db3561c6d8e1cda38d9c1cd9672e436d836d1b8366b61b6c1b3806d68d9ce38e4e71c78e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l pass_llrlllllrrrlrllrllrrrrlllrllllllrll pass_llrlllllrrrlrllrllrrrrlllrllllllrlr

theorem pass_llrlllllrrrlrllrllrrrrlllrllllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x72f139788
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r pass_llrlllllrrrlrllrllrrrrlllrllllllrl pass_llrlllllrrrlrllrllrrrrlllrllllllrr

theorem pass_llrlllllrrrlrllrllrrrrlllrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l pass_llrlllllrrrlrllrllrrrrlllrlllllll pass_llrlllllrrrlrllrllrrrrlllrllllllr

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x72d3968e6731cce60d9c735a6b46b935c8386ce39ad35a35c9ae41c1ba74336366b4d686ce636730d66cc6b36606e0dd3a19b1b35a6b436731b3986b366359b303700
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlllrlllllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b33b1d878ec18e71b370d9cda0e6e1b36c06e38e71c3671b8f035a6bc7878f039d3a3a7406b4d9d8ec3c781ce9d1d3a01ad366b0d69acd9803c787c19d8ec3b1d831cbc4dc8da6d61d3b30736c3a740e71b8738e70738dc39c7381ad39c78f0f11ce9d1d3a035a6cd8d36c0d69cccde861ad3c7878f066e9d0c00
  decide +kernel
