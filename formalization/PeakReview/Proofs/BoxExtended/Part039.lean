module

public import PeakReview.Proofs.BoxExtended.Part038

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7646 leaves, numbered 301785 through 309430 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrlrlrllrrrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7a4e34dc6d86b4f19b8c3999e70f0db86e01cdb0db1b35a06d6e2790e74763cb00e719b6c3b0d99b71b60db83726e41ab71d8eb06ce741ce036d1d86b3666cc35b638e700de49d2ec9d00
  decide +kernel

theorem pass_llrllrlrlrllrrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r pass_llrllrlrlrllrrrl pass_llrllrlrlrllrrrr

theorem pass_llrllrlrlrllrr : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.r.r pass_llrllrlrlrllrrl pass_llrllrlrlrllrrr

theorem pass_llrllrlrlrllr : extended.l.l.r.l.l.r.l.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l.r pass_llrllrlrlrllrl pass_llrllrlrlrllrr

theorem pass_llrllrlrlrll : extended.l.l.r.l.l.r.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l.l pass_llrllrlrlrlll pass_llrllrlrlrllr

theorem pass_llrllrlrlrlr : extended.l.l.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cb93973a30db871b1b8d9b36839c3671b35a1b8db00e719e3c31b2e9d1873b0db1ad6839e0e5d3a1b70366b4da1b35b31b41d3a1b3395b3835a66e338d6c0db86b9c00d9b35b21b35a6b9c40d6e26b91b2e78e84d96db3a08763b4c8d6d1ae71ce1b1c035a66e8d8d6c6b61d3a0da1b33a7469e63a3a741b06cd69a366b4d06cadb1723656e628f19d8ec338d4733a7466c680
  decide +kernel

theorem pass_llrllrlrlrl : extended.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r.l pass_llrllrlrlrll pass_llrllrlrlrlr

theorem pass_llrllrlrlrr : extended.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7c77380eed039b9d40e9b36c7078e6d341b395cb90d9ac6cde196a039d1ae71bc835dc3b83701cec35cce61af1c6c07374e81b39c7839e1dc36b606e7a06d6c39b39c0e6b66b40e7a1b5c3a6b5c00e66ce70db81e339ad86e0d9cc39b370736e0738d9b1ad9e039c6e36d01e8dd0e9cb6e1c1e635b4c00f25e4f21e2e713c5cdb38239ce39c173a3b1d8386dd3a0b69b35a359b8b4100
  decide +kernel

theorem pass_llrllrlrlr : extended.l.l.r.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l.r pass_llrllrlrlrl pass_llrllrlrlrr

theorem pass_llrllrlrl : extended.l.l.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.l pass_llrllrlrll pass_llrllrlrlr

theorem pass_llrllrlrrl : extended.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b4f19e30f3c1f073c6cd720fb01b8db1cd83c6d8e6c0e7386cda399e31b3981d8e9b358039d8673b0c76c3cd839c3d1db061ce39b9839b46d399ce340e786e39b40d9ad1acde1c6e381acd68e67278e8e6371b61b80735ac366cd680d9b46ce6366c1b36366b1b41b398d9b360d9b1b3981acd68e719ce31b33660d66c73339c6366835b1acd986b6366c00
  decide +kernel

theorem pass_llrllrlrrrlllll : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x78e3a746c399b30db1b369c1b4db073369b0d99b8cdc635a0db31b6606da39c3731b47380e66738c6cd86b698d6d30da743666cce718d86b5ac706d98da0e669d38d80
  decide +kernel

theorem pass_llrllrlrrrllllrlll : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6e4e8da70d6c9d1ad93a0
  decide +kernel

theorem pass_llrllrlrrrllllrllrll : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6cce9c6368d6cc6b69874e86b366d0e5ad36836c6d06cce9c6835ac71ba4f23a70d6b631ac793835ac0
  decide +kernel

theorem pass_llrllrlrrrllllrllrlrl : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e4e8e635ae6631ada61d3a0d6c3674e3471b8da39c367361cb646d8da0d73306b58cd91cb59ce3470d6c86d3c8e70d6e1ad986ce835b0d6c6b5a1b331b63586d8e8d39c686e4b9355c835a65a8d6cc66cd8d8d9a6c35cb06cb074b98d6a5d20
  decide +kernel

theorem pass_llrllrlrrrllllrllrlrr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ada636d23a743699ccd98da1cb59ce31c1ad98dc8359ac3678e1b61b3b1c36768f01b33671b0da39b1b1ce366e0d9b81b33c9d1cc06d335cc6b60da6733670da07638db1c3c673a39836e1b1b370d86cd6e0d9b0d6c6cd86e3700dc6d86e1b8db0db06b3a66873636c6d83673839c6d8e86cdc0d6cc6b691d3a1ab58d96b30d6c6b4035a6d1cce63719b8e06cce638d9c6ce1b339c6806ba4dd23a7435b36631ad6c46b693c80
  decide +kernel

theorem pass_llrllrlrrrllllrllrlr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.l.r pass_llrllrlrrrllllrllrlrl pass_llrllrlrrrllllrllrlrr

theorem pass_llrllrlrrrllllrllrl : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.l pass_llrllrlrrrllllrllrll pass_llrllrlrrrllllrllrlr

theorem pass_llrllrlrrrllllrllrr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ccdc730da36b91ba1ae63696ce70da0e5ce1ada606cdc6c0d9ccc71b693c8e9c396b39c68e1adc46b693c835ac0da66ccda74730da1b3359d38d1c0
  decide +kernel

theorem pass_llrllrlrrrllllrllr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.r pass_llrllrlrrrllllrllrl pass_llrllrlrrrllllrllrr

theorem pass_llrllrlrrrllllrll : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.l pass_llrllrlrrrllllrlll pass_llrllrlrrrllllrllr

theorem pass_llrllrlrrrllllrlr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ada6372369d0d99ace9c6361cb5ac61ad98da0d69ad0
  decide +kernel

theorem pass_llrllrlrrrllllrl : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l pass_llrllrlrrrllllrll pass_llrllrlrrrllllrlr

theorem pass_llrllrlrrrllllrr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e8ed0e9ccde387074d6d303787a383a73373c1c1b98e71bc7836c07336c70e786e5cc36b981cdc1b6e0dadc0dc6cdc366cdc06e366d1b367300e7875e239ada600e66d8d878cdd1a35a36b706d86e366d8366e078ce7473007a36e43a6b6c46d35ac80
  decide +kernel

theorem pass_llrllrlrrrllllr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r pass_llrllrlrrrllllrl pass_llrllrlrrrllllrr

theorem pass_llrllrlrrrllll : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l.l pass_llrllrlrrrlllll pass_llrllrlrrrllllr

theorem pass_llrllrlrrrlllr : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6d8db0d9e8db41b70399d38e706b61cdc8e74399b9c386d2d9d3347072db1c35b4c0d9cce6036c6d86cdb46e837381ad636c3999b9368e706b580
  decide +kernel

theorem pass_llrllrlrrrlll : extended.l.l.r.l.l.r.l.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.l pass_llrllrlrrrllll pass_llrllrlrrrlllr

theorem pass_llrllrlrrrllrll : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x733936d86e1b8db0dc0f1c6dc386e36c6da0dc73839b61b6366b41b8e6d00e6e1c7370e1b63a398dac6d987381ce366e0e6e0e746d8ec1cdc0e6d1b35cc1b38da6cdc606cdb0d73606cd68d69b33660d69ad1ccd39c6c736380d9b61b366b400
  decide +kernel

theorem pass_llrllrlrrrllrlrlllll : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cce6371b86e1cdc360dc71b31ce366e0e6e0e71b36c1cdc039b86c7370e1b4e8e636c6d87381b8e4d8d8dc7361ccd9ad06d8d6e06d8d6c366d1d60e71cec00
  decide +kernel

theorem pass_llrllrlrrrllrlrllllrl : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8e6d0e6d1b35b039c6cdc0db1ad686cd68ecc1ce36760369c6b98d9b8c1ad8ce66e386b581cb670d6d306b4d6b0e6731ce3636c703666cc6d1b8e358e71a6e3360359b35a1b335a6d00ed17626e38ec474ae946cd98d9c6cdc370366c6d3639726d035c6b4733636c6a7306ce569cae50369ae61b4d9b306b635b30d9acd680d9b1b8e70dc371c9b06b95a6c1b3367469b3472b50d6cc1ad399cc35acd83666b35876600
  decide +kernel

theorem pass_llrllrlrrrllrlrllllrr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b39e0e6e0e71b36c1b70371cda1b368da6b981cdc366d81b6366b4366b46b4d99b3039b1b8db00e5e26e39c1cba4d721cdb0da6e60da7336706b6399b6360371b61cda366b40d9cce61ace66c1b36371c6e3835b4d8d81b636c366b46b5a00
  decide +kernel

theorem pass_llrllrlrrrllrlrllllr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.l.r pass_llrllrlrrrllrlrllllrl pass_llrllrlrrrllrlrllllrr

theorem pass_llrllrlrrrllrlrllll : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.l pass_llrllrlrrrllrlrlllll pass_llrllrlrrrllrlrllllr

theorem pass_llrllrlrrrllrlrlllr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x733c6c3b878736d8371b6039c6d36c1f1e0dce0d9cda39b60738dc6e00db1b86e3c78367381b3c8e70e5b386b6986d8f206b939a3c5d89ce390db1cda1b38d9ad81cdc35b81b4d730da6cd9c0d6c6b58738d66b40db1cda1b38d9ad800d69ccdc61ae6371c6ce70dc073366359ce30d99cd361b8d8dc39b1adc1b3600
  decide +kernel

theorem pass_llrllrlrrrllrlrlll : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l pass_llrllrlrrrllrlrllll pass_llrllrlrrrllrlrlllr

theorem pass_llrllrlrrrllrlrllr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1db0eb60dc733670766c0dc6d87368dad80f38d87661ccda6c6c3b306d63ac35ccd1d980
  decide +kernel

theorem pass_llrllrlrrrllrlrll : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.l pass_llrllrlrrrllrlrlll pass_llrllrlrrrllrlrllr

theorem pass_llrllrlrrrllrlrlr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e36c39b61b3673039b1b8db039b46b67306d399cc3669b8e39b8701cdb0db1ad680d6c6c6ce70d9e341ad8e3671b70dc1b366073369b4366b6381ccd98d6cc371b1cdc361b8dc8e70d6d86b6707380e719b8e361ad46f0e6d8366e0e6d1b36c1cdc0f274731ad6636d30e9c03666b4d6cc1b4cd99b31ad00
  decide +kernel

theorem pass_llrllrlrrrllrlrl : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l pass_llrllrlrrrllrlrll pass_llrllrlrrrllrlrlr

theorem pass_llrllrlrrrllrlrr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x73b83e3c1b7036dc1cd9ce06e369b61b98dc770f00dc6b366b403b1e706ec74373a06e6e1cdb039c736c39b603c6e1ce70e7879b0ee0371ce1e3b836e3706e6c01b8db0d69ce39872e4ec71b63800
  decide +kernel

theorem pass_llrllrlrrrllrlr : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r pass_llrllrlrrrllrlrl pass_llrllrlrrrllrlrr

theorem pass_llrllrlrrrllrl : extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.r.r.r.l.l.r.l pass_llrllrlrrrllrll pass_llrllrlrrrllrlr
