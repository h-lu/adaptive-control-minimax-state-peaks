module

public import PeakReview.Proofs.BoxExtended.Part017

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7955 leaves, numbered 139323 through 147277 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllrrlrll : extended.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b3636c366cd86c3671b630db1b46cdac1ae6366c366d0738e6369b1b03669b346ce1b4e398dc9b474e0d9c1b3634d69ad1a1ad8da35ac6d0e6731cce61b4da0d99cc6d35a3603c5c9a9e2f13c51d2cd2dab1ad619d389b2835cc6cd36986e1b26a74cda6c3699b4d839b4356a9ab544d9472d34d6c9a8d6b165b2d4d0d9d0ea64d4d6c9b1ad9361ad93535b31b06b4d686ad5356a274ca1b0
  decide +kernel

theorem pass_lllllrrlrlrll : extended.l.l.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b53728e569aa6d8dac3639c4da7450
  decide +kernel

theorem pass_lllllrrlrlrlrll : extended.l.l.l.l.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cdc8db1b983731ad986e6366ce0366cd86cd9b0399cd86d8cdb1b606e38dc6e0e6e1c739b0e6e01ccd8d9b366c0e6c7386c6d8e366c6cd80dc6e1b1b8dc39b1b3701b370d9b0dc366d1b46cdc399cc01ce369ad0da6e46b64d6c80d731ad987336635b306ccd9cc70d96cd630d66cd346b6606cd98e66cc1b366c38d9b1b0d9ae471a371b3706c6d8da6b439b41ad8e6730d8d90dc7386d36c1b61b3346ad356a34c738e70e71ce0da35a72d1b1ad30e5d31ad1b1a835ad31aad6680
  decide +kernel

theorem pass_lllllrrlrlrlrlr : extended.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7368e9b43726b6c61b935b630371b60d6e1cce6d81cb70db19b8db01b38d6cdc0dc7386c6b5a6b40d9c6cd9ce0738e70d8e66cd8d6806cdc3a674da035c9cb6c61ae4e5b6306cb66e361c36c66cd8e5c8d8365b39c386d33671cce61b01cd8d9b0739b0ce4dd16366cd871b8c6cd68cc369b46d3686e1a9b29b6370da6d0db0e64d5a9960d69d40
  decide +kernel

theorem pass_lllllrrlrlrlrl : extended.l.l.l.l.l.r.r.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.l.r.l.r.l pass_lllllrrlrlrlrll pass_lllllrrlrlrlrlr

theorem pass_lllllrrlrlrlrr : extended.l.l.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8d9b0f0dc7361b36366b606dc0d9b1ce8e741b86cd35a6a3966a72d365839b40d6e366d06dc1e8e35b1cb61b370e6736039b360738dad0e9b46b935b20e6d835cc72c6b636686cb663658dc66dc361cd8cd06cd7300
  decide +kernel

theorem pass_lllllrrlrlrlr : extended.l.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.l.r.l.r pass_lllllrrlrlrlrl pass_lllllrrlrlrlrr

theorem pass_lllllrrlrlrl : extended.l.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.l.r.l pass_lllllrrlrlrll pass_lllllrrlrlrlr

theorem pass_lllllrrlrlrrl : extended.l.l.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb939723c5c9cbb10d66b35875961c6d8cc6d58e339472d3968f17272e439c71ac6ce361acd66c35cb90db0e9c70dac746c73380db5435a72d35a1cb4d99b1acc1c3969a9cb935a1accd399c6b1acc1c6cd668d6cd0d80
  decide +kernel

theorem pass_lllllrrlrlrrr : extended.l.l.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b3c39b1e0e6c7361b370dc0db61b66d41b6c3b81b8db0d9b399cc0e786ce70736c0366c6d636c1ce371b8371b60736371b0db1b60dc73686d35c8da6d06d8db01cd8e6c399cc6dc370db1b81d2e4dcc74763a0366d86e39b06ce6730d9ccd80d9cc6cd872d36c71cc3674cd0738d9b0da71b38366cd1b36600
  decide +kernel

theorem pass_lllllrrlrlrr : extended.l.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.l.r.r pass_lllllrrlrlrrl pass_lllllrrlrlrrr

theorem pass_lllllrrlrlr : extended.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.l.r pass_lllllrrlrlrl pass_lllllrrlrlrr

theorem pass_lllllrrlrl : extended.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.l pass_lllllrrlrll pass_lllllrrlrlr

theorem pass_lllllrrlrrl : extended.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8cdb8636c58db1c6ce6c386d8ce4371ce19b3a6a35ad226d2a6cd8e99cc39369b46d3a1adc4d4d6d26b41cc359b19d2835cb27436b455b4d6c8e349d52ab965cb272ab665916a44
  decide +kernel

theorem pass_lllllrrlrrrl : extended.l.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6d8cdc6cda1c3673619ad356c88e73871b3636c6cd83706cdc6e0e35cd1b34d6687039ba1b39d066d366b836b90e474e8f26b710e9a9ad4e50cd578b351d4473a39d0e9ad91b935b630398dc72dc1adc399bb01b38e598d99ae706cdc3636d206d8db03726b6c46b935b621cb66e136c5b4e88e5b371b831b6335b1ad181ce1b633353738669b28db155b36368d33543a40d69d0
  decide +kernel

theorem pass_lllllrrlrrrr : extended.l.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6ce6399b8c39c6ce1b8e36c7035ce2738cdc73d061ce39371b61c8dc6d8731b8dc37474d720e603569ad35a1b596a0
  decide +kernel

theorem pass_lllllrrlrrr : extended.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.r.r pass_lllllrrlrrrl pass_lllllrrlrrrr

theorem pass_lllllrrlrr : extended.l.l.l.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r.r pass_lllllrrlrrl pass_lllllrrlrrr

theorem pass_lllllrrlr : extended.l.l.l.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.r pass_lllllrrlrl pass_lllllrrlrr

theorem pass_lllllrrl : extended.l.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l pass_lllllrrll pass_lllllrrlr

theorem pass_lllllrrrllll : extended.l.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b33666b596c9ab50e8d53666cb93568746ac3a5a74b41d986ccd31b3359b335a1e61ccb1b363ad30d9a61d2d3b1683b530d99a61e4b4ecc5a0
  decide +kernel

theorem pass_lllllrrrlllrll : extended.l.l.l.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d2ea4e5c8d8f1b86c6e1adb21cb934b5974c46cd3636a34d946e4f4c8d6732d96c836c71b3341b5d266a8356ba92d535ab531d1ab0e0e95d299d49a8e5c9b19b39e50d730ec7435b2d31d1ab1e3a3606b5ab1d1b1b8e8d86ac1caccd5a635a0
  decide +kernel

theorem pass_lllllrrrlllrlrl : extended.l.l.l.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x738d8e71c366738c39c73a1b8e7072e4da1ad9c35ad30db31d0e66b5ac1ccd46b70d6a039c678e361ad46ce8d37468d8d9726ad40
  decide +kernel

theorem pass_lllllrrrlllrlrr : extended.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8db0dc6ce5a0dc6dc0db1d61b68eb0738e76035b4c6b69874e874cd99cdc361b990e99cccd968e0dcc6e980d6b4746b666c3a1b63a36c741d2e93a5d21b8d8db1b0da35a6c6c74e3635a69cc0e719b3361b46ad4d8d0da66ccd635b306d335a6c68369b1b1d38d3596cd06b65b27506ad3634d46b4dccc35cb4d5a0d66c69a80d99acd5ac1b3351ad8da86b5a3b30d58d9d86c1b93398e596d21ada63a34d6b1d1a363556ac9d40
  decide +kernel

theorem pass_lllllrrrlllrlr : extended.l.l.l.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.l.r.l.r pass_lllllrrrlllrlrl pass_lllllrrrlllrlrr

theorem pass_lllllrrrlllrl : extended.l.l.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.l.r.l pass_lllllrrrlllrll pass_lllllrrrlllrlr

theorem pass_lllllrrrlllrr : extended.l.l.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ada6c6c3b30d72e9368d87660dac746b99a3a0e97498
  decide +kernel

theorem pass_lllllrrrlllr : extended.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.l.r pass_lllllrrrlllrl pass_lllllrrrlllrr

theorem pass_lllllrrrlll : extended.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.l pass_lllllrrrllll pass_lllllrrrlllr

theorem pass_lllllrrrllrl : extended.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3366738db1d839c6d8ec0ec5d989e2eb107661b336738d9c1d986ccd9b386cdc1cb935c83b306ce71ce0ecc3666cd8d8da6c1d981d98bb313b3176620ecc1b339c6d8ec1ce36c6d81e3a3b1d0e71d8e80f2e93a5d230d99b3668f338366ccd9876c60db1ad61b3635ce3603ac747662763a3b1d01dd2e9181e4bc93b3176620
  decide +kernel

theorem pass_lllllrrrllrrll : extended.l.l.l.l.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ad9c6b4d721b8f0de46b5cd807835d3c8d6e2790ec751af1c6c3b20e0dd26c672b978365b639c383719c6adb41b362dc6b86d8db07039dc46cd96e4de01b4f388d6738b9c7386e37003792f89e406ad6e71c896b72e449ad9b86c6c3b235ce39c39c361d907035cf0e6e0e783a5d3a1cb9d01af1d876c3ac1cf0f1e06e9360738cd9ba1b39d9078f0764ea3b4d8c76439d1e3ac035b6c3b30d72d87660dc761b8ec0e9749d2e900
  decide +kernel

theorem pass_lllllrrrllrrlrl : extended.l.l.l.l.l.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad399b8c39c73878db839b839c736c1b8dc03666c9b339c61cdc370da6c35b61ad9c1b636b06cdb4366cd720db86dc00
  decide +kernel

theorem pass_lllllrrrllrrlrr : extended.l.l.l.l.l.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ce3c70f1c735b839b60371c6ce1b8d9b60dc6cdc0d9b87370d6e701cdc36c6dcc00dc736c1cdc1ce3c760e6e06e635b4c3a74399b9378c1d3396cc6e7181ad8d7301ce36c7439c73a0e9749cb90d9c6cd9ce073398d6cc39c6cd873a370dc6d873806ce366b983666b4d6e301ad8f1c6e6c36c0d99b636c35c9ae40d9c6c73a398d9b1ad86e3701ae71b8e86e37072b9720366b661b399b4d81b4d6e30d6e3635c9b000
  decide +kernel

theorem pass_lllllrrrllrrlr : extended.l.l.l.l.l.r.r.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.r.r.l.r pass_lllllrrrllrrlrl pass_lllllrrrllrrlrr

theorem pass_lllllrrrllrrl : extended.l.l.l.l.l.r.r.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.r.r.l pass_lllllrrrllrrll pass_lllllrrrllrrlr

theorem pass_lllllrrrllrrr : extended.l.l.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d3a3ccc7439d1d8e8398
  decide +kernel

theorem pass_lllllrrrllrr : extended.l.l.l.l.l.r.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.r.r pass_lllllrrrllrrl pass_lllllrrrllrrr

theorem pass_lllllrrrllr : extended.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l.r pass_lllllrrrllrl pass_lllllrrrllrr

theorem pass_lllllrrrll : extended.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.l pass_lllllrrrlll pass_lllllrrrllr

theorem pass_lllllrrrlrll : extended.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b339725a6ccd7525aa6b56a750cd51c3c8d99470
  decide +kernel
