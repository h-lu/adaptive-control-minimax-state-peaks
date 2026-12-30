module

public import PeakReview.Proofs.BoxExtended.Part042

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7852 leaves, numbered 332372 through 340223 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lrrllllrrlllllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e4f62396d8c6b6c439e8e19cf90e762e6e1c1d396ce63039b06e6633c9c74c72d66cd8635a8d6d8c6e906d06b633c71ae635b48dc9d06d0da66b3727474e0e0369ad0
  decide +kernel

theorem pass_lrrllllrrlllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.l pass_lrrllllrrllllllll pass_lrrllllrrlllllllr

theorem pass_lrrllllrrllllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e3b91b9763039b0f1cd78c1b8de1c6dc3780d731b3c75b0370e7879c37339b01b3d1e801b8f475c80
  decide +kernel

theorem pass_lrrllllrrllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.l pass_lrrllllrrlllllll pass_lrrllllrrllllllr

theorem pass_lrrllllrrlllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e7838dc7636ce606dc0dce1e2f8635cd7223bc16cec797303c1da2da6d2ec5cdc31a860786cf163978e1da2e710db8786b9c1ce2c6f0f26dc6d039cf40dd1b46e36835b26ad9c72645ce20da7540
  decide +kernel

theorem pass_lrrllllrrlllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l.l pass_lrrllllrrllllll pass_lrrllllrrlllllr

theorem pass_lrrllllrrllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1bc4f16ce73e208e67370f06cdb83c3c6f8874dcda235d8c6d8b71ccf270701cdb00
  decide +kernel

theorem pass_lrrllllrrllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.l pass_lrrllllrrlllll pass_lrrllllrrllllr

theorem pass_lrrllllrrlllrlllllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b363b36179c26cd8e6c6d39b80ecd839c6b93573c21e701d9b0bce1366c72f139e1b8ec0ec5d989b3a3b10766c1ccee15cda3a274ae943ce00
  decide +kernel

theorem pass_lrrllllrrlllrllllllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x72f13c78736c3b80ee179c26cd9cc3ce0e66e361e60371b3706d8d9cd81cd8d6b0e71b4d7206d8db0e6c6e366e036738746cd6c359cce7006cd9b8366e1b8e6c371b60366c6d39b839789b3c39b1dc00db1b71c86cce70d7361a6b98d60738e573c274adc6d8791039c6d8d86e398dc6d87381b370d726d0d9cf06e3706cdb0e6c6cda0e71cd806e370dc73c1cd83966e4f23a60d6ce472b51b70d35b1b0d9d1ad9b069b36c35800
  decide +kernel

theorem pass_lrrllllrrlllrllllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.l.l pass_lrrllllrrlllrlllllllll pass_lrrllllrrlllrllllllllr

theorem pass_lrrllllrrlllrlllllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x736e0e78f0ed1db00db70e6d81cf0e6d86e366e01cf83c6dc0e7386e371b606cd8e6c7370d9ce00da73986d8dc78e06ce639b1cd8d8371b386cdc371cd873600366c6cf3704f1f06d8d9cd83b8db00edc1e7076d1b97209cd8dc770f03b8d8369b1b639b839c6e3a1b8e701dae46c00
  decide +kernel

theorem pass_lrrllllrrlllrlllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.l pass_lrrllllrrlllrllllllll pass_lrrllllrrlllrlllllllr

theorem pass_lrrllllrrlllrllllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ce39dc7c06ee139e1b8d9cdc0ee36d003b4de28366c7c2f384e6d879b06e366d0f380ecd85e709b36366c6b4d9ce03b360e71ae4d5b321e700766c0
  decide +kernel

theorem pass_lrrllllrrlllrllllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.l pass_lrrllllrrlllrlllllll pass_lrrllllrrlllrllllllr

theorem pass_lrrllllrrlllrlllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cf83b60e6c6dc369cf0dc7700766c0e7386e3b1f1e01cd8dc74db8ee006cdc369b39e0366e1b8da1e370e6736c0d9cdb072dc740366c72f13c787370ee03b85e709ce6c3b360dc6cda1e7000
  decide +kernel

theorem pass_lrrllllrrlllrlllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.l pass_lrrllllrrlllrllllll pass_lrrllllrrlllrlllllr

theorem pass_lrrllllrrlllrllllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6f85e708de70bce10
  decide +kernel

theorem pass_lrrllllrrlllrllll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.l pass_lrrllllrrlllrlllll pass_lrrllllrrlllrllllr

theorem pass_lrrllllrrlllrlllrlll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ce371b83c66e37239d039e1b9e0dc73c06de0d9b70371cf0736c36c6cd9b01ce39cd83671b4d6cc00dc6e1b8e6e0de1b701acf27474e06ce78371cdc0f1db0736c371b3701b8e6d0e6d1b4d9cc035ce1adb186d98dd21b63a367386ce71ce035b31c738dc6d835ccd03699b36636b074b6738d87400
  decide +kernel

theorem pass_lrrllllrrlllrlllrllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdc39e1e7836dc0371b873cf037b0ee06ce6d86e3673800e6e1b9371cf01ce39c3973a1cb6c706b98db620736e0e78bb61e700f1e1b9d81b39b60e5b8e81b8d9ce0ecdb0366e1ad9b0738d69ad9036c6b661cdc371b8db01b39c36c366d86ccdc69ce000
  decide +kernel

theorem pass_lrrllllrrlllrlllrll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.l.l pass_lrrllllrrlllrlllrlll pass_lrrllllrrlllrlllrllr

theorem pass_lrrllllrrlllrlllrlr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e39e0e6e1d8736c36c6cd9b00dc761b70e73c06ce6c368e71b8dc1ccd39d1ce00
  decide +kernel

theorem pass_lrrllllrrlllrlllrl : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.l pass_lrrllllrrlllrlllrll pass_lrrllllrrlllrlllrlr

theorem pass_lrrllllrrlllrlllrr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b7c0f1e1b6c3cd80de70f381db0f38371b39b81db1b7200
  decide +kernel

theorem pass_lrrllllrrlllrlllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.r pass_lrrllllrrlllrlllrl pass_lrrllllrrlllrlllrr

theorem pass_lrrllllrrlllrlll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l pass_lrrllllrrlllrllll pass_lrrllllrrlllrlllr

theorem pass_lrrllllrrlllrllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7370de1e78373c3c6dc00f1e1cee0df0f81b3e1ce7606e39cf3c000
  decide +kernel

theorem pass_lrrllllrrlllrll : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.l pass_lrrllllrrlllrlll pass_lrrllllrrlllrllr

theorem pass_lrrllllrrlllrlr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x76e0f370366c7366f80f17b83ce0773b03cdc0e71b6371be0df00738e6e1cf879c1e6c3ce000738dcbd846f385d9b080
  decide +kernel

theorem pass_lrrllllrrlllrl : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r.l pass_lrrllllrrlllrll pass_lrrllllrrlllrlr

theorem pass_lrrllllrrlllrr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b8f1cdc1e39b80db873781b8e6de039b61b7c0dc6d8b9b1b600dc6df0876373b0e76039e70f36078de0e6e1ce371ce06cd8e761b4d9cf0000
  decide +kernel

theorem pass_lrrllllrrlllr : extended.l.r.r.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l.r pass_lrrllllrrlllrl pass_lrrllllrrlllrr

theorem pass_lrrllllrrlll : extended.l.r.r.l.l.l.l.r.r.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l.l pass_lrrllllrrllll pass_lrrllllrrlllr

theorem pass_lrrllllrrllr : extended.l.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6df0378738f0e6f06cde00f1f0770ed839b86dc39be06f1dc0f1770ed001e3c36e1cf1db00db8737839e06ce9c7381b8e73c0e5ec3cd81cec36d1cd9b00e7c46e636d21b638e73873c7036c71b8dc6e0dccc0e66ce70db072d9b8d1b400371b4dce21af18f1735ce0c3c66de0d873634dcc6e93c8da741ce00
  decide +kernel

theorem pass_lrrllllrrll : extended.l.r.r.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l.l pass_lrrllllrrlll pass_lrrllllrrllr

theorem pass_lrrllllrrlr : extended.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cde0f1bc0de1cde3e01e36d0e6e61d399cde0e00
  decide +kernel

theorem pass_lrrllllrrl : extended.l.r.r.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r.l pass_lrrllllrrll pass_lrrllllrrlr

theorem pass_lrrllllrrr : extended.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6e3c73780dc78e7c3cdb006cf1cf620736f80e72f37079c03c737621b3b85cd88f17c386cdc6cf88336c6b9c68600
  decide +kernel

theorem pass_lrrllllrr : extended.l.r.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r.r pass_lrrllllrrl pass_lrrllllrrr

theorem pass_lrrllllr : extended.l.r.r.l.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.l.r pass_lrrllllrl pass_lrrllllrr

theorem pass_lrrllll : extended.l.r.r.l.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l.l pass_lrrlllll pass_lrrllllr

theorem pass_lrrlllrl : extended.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad8e5ce0e5c9cb0f87c1f81e8f60fb01cf0f1c3a766f1e01d9be036cdce3900de8e9c0d726a6b36e9d0636f419dad350878e4f2e7072e6397201cec33c766c1ecd80d74f230d726738dbd070e6da47876a886cad9b1cb661e52ea920e5766e71a0dce83ce1e41b69a61adb5a6a1789e28f2e4a03669ad1b3939c72359b2c0
  decide +kernel

theorem pass_lrrlllrr : extended.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cdcdc39b036dc1d9b0de1cf88ec6db1d01bc366e637300366b1b38cdb8738d9cb071ce9d0e078f0d9c7360e6739d81b361e335b83b8786dc370d9b40d9adc367306d339c66d6c39c1b3a746036d69cb903e2746b6635cc1b600
  decide +kernel

theorem pass_lrrlllr : extended.l.r.r.l.l.l.r.ok :=
  Task.join extended.l.r.r.l.l.l.r pass_lrrlllrl pass_lrrlllrr

theorem pass_lrrlll : extended.l.r.r.l.l.l.ok :=
  Task.join extended.l.r.r.l.l.l pass_lrrllll pass_lrrlllr

theorem pass_lrrllr : extended.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6fc43ae1e366e2d903731b0ee1b8f87707363c736c01f24e5b2db1396c81b7435d20
  decide +kernel

theorem pass_lrrll : extended.l.r.r.l.l.ok :=
  Task.join extended.l.r.r.l.l pass_lrrlll pass_lrrllr

theorem pass_lrrlr : extended.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73c39b5836739be01cdb039fb01b8f61f0e6c6cdc01be2f10dc5ce2738bc46f0f1f80f0db61ad3c7878dc07837386cce787c0761b6635e38e60f007f03ec3dc037c1ce3c39b86cdc0739c3e1cdb80dc78e6d81b636e0737c3cf00dbe0738e7361cd9b80366d378873e237272e6c400e7c5cda21ad3636d1b9c730786e36c26d36cd0b6c6d87800
  decide +kernel

theorem pass_lrrl : extended.l.r.r.l.ok :=
  Task.join extended.l.r.r.l pass_lrrll pass_lrrlr

theorem pass_lrrr : extended.l.r.r.r.ok := by
  apply Task.checked _ 0x7e0f7f007cfe0f7000f8dc1d9b07f81fc73f001f2790f99be03f84fa3b36037a400fe13e77c07379b0f3803bf08df38403e49f3771b0f3037077cc47000
  decide +kernel

theorem pass_lrr : extended.l.r.r.ok :=
  Task.join extended.l.r.r pass_lrrl pass_lrrr

theorem pass_lr : extended.l.r.ok :=
  Task.join extended.l.r pass_lrl pass_lrr

theorem pass_l : extended.l.ok :=
  Task.join extended.l pass_ll pass_lr

theorem pass_rll : extended.r.l.l.ok := by
  apply Task.checked _ 0x7f3d8a0bf629e9410
  decide +kernel

theorem pass_rlrllll : extended.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ffe41ec0fe708f901fc23f0bb11de4794ee341b3686cd881fc27d10d9cf6280fce13ec2791d7931b361ad23b5a340f926cea600
  decide +kernel

theorem pass_rlrlllr : extended.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ff87c0fa3d01f8a79e3e071ced1e6c0e01fc3e07f847e7080e73e3ad1d6c0f0f9e075c8ed8dcd8078f5000fce13fec01f47f081f85f0f81bad0eb475a079c2f3879c0dd6c1ceb600ef385379c3ce0ecd87c003e709fd9b01f3b203f9c23d03e70bcf079c0eb661e71ce075b30ecd366c03ce17d1e83ce0771c68f388ece3635a475b1b8680779c3ce0ee37079c06f26764c000
  decide +kernel

theorem pass_rlrlll : extended.r.l.r.l.l.l.ok :=
  Task.join extended.r.l.r.l.l.l pass_rlrllll pass_rlrlllr

theorem pass_rlrllr : extended.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fe283e7c78770ec00
  decide +kernel

theorem pass_rlrll : extended.r.l.r.l.l.ok :=
  Task.join extended.r.l.r.l.l pass_rlrlll pass_rlrllr

theorem pass_rlrlr : extended.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_rlrl : extended.r.l.r.l.ok :=
  Task.join extended.r.l.r.l pass_rlrll pass_rlrlr

theorem pass_rlrr : extended.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_rlr : extended.r.l.r.ok :=
  Task.join extended.r.l.r pass_rlrl pass_rlrr

theorem pass_rl : extended.r.l.ok :=
  Task.join extended.r.l pass_rll pass_rlr

theorem pass_rr : extended.r.r.ok := by
  apply Task.checked _ 0x7dec20
  decide +kernel

theorem pass_r : extended.r.ok :=
  Task.join extended.r pass_rl pass_rr

theorem pass_root : extended.ok :=
  Task.join extended pass_l pass_r
