module

public import PeakReview.Proofs.MixM0Base

/-! Mixed root zero, proposed leaf ranks 11915886 through 11937518. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlllrrlrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d35d235a72e61ad356cc136c8d69d2da472d8e6730d69b335826e710da5d26b4b5b311d2e98d9d30d99b31b335a609b363c646b62d6c4d6cc5ad988e99d31b4e369c1b34d9a35a6c6b3604e6c73a39d0835a9acd987361b35a31cd8b46e31ab5365b2366c35a6b46366c668dd861acd359a355b334369b50d5a9ab5a1c36719a3c6cd86359a6ccd1b34d8d99a1ab5356a1acd6359a6b3439b06b4d5a8cf11cd8d9b0c0
  decide +kernel

theorem part_llllllrlllrrlrlrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b38d399b1b360d9b0db361ac730e66cc6d36369c1b35a1ad3635a6b439b035ad1d4d1acd68d69ad039c5c9b33966b0d9ab41ab669b0e86bac3b303669b473361b36635b0d9b1ad07336356cc6b46b4da06b366359b30d9cc6b3660d9b06cd8d635b1ac3666c6cd1b3366366c0d669acc6b34d359b1ac0d69ad1b38da6d06ce701ab5365ce2356a9ad50d69ad1ad4d6a06cd8e39a6d1b360d9c74cd83a6c66b4d98da6e06b9c0d69ac6d361acd98d9b0d6b1ad81b4ce635b1b1ad3606b4d9a366c6cd8367380d69ccb51ab355aa1ad355a8d69ab500
  decide +kernel

theorem part_llllllrlllrrlrlrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b70cf26c9b4dd21b740dccd86b878793c8e70d6c6d86d8db0369b0dce361b380db1b1c6cce71b0d9b436c6d81d3a3a366738d1ad8763a03a674c6d938dc9c1b34d8d366c68e9c731b361cc6cd8d63606ccd8d366c68e71ce1cd8731ccd39a398359b1b1ad8d1b36358d98d99b1b00d6c4
  decide +kernel

theorem part_llllllrlllrrlrlrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1bc3744dd0f26c9b68371b1b366cd826ec8738e70e6e61366dc40db1c74e1cce61ce1d38d8e66c36706cda366c366b46cd839b1b86cd8db039c366ad1b3586b635b06cd8d6c366c6d81b380d99ce361b386cd98dc1b4db0dc366d8738371c39c6c6cdb0dc1ccdc06ccd98d6c366cc6d0db1b61ce1b63c39c1b361d3a3636c761cc359b00f25d31d3372706b4e33669b1a366c6c6c6d8f0e70e6c341b363634d9b1b46c39b1b1a6d8dc39b0e60d66c6c6b36361b34d8d98e66c6b46cc0366c4
  decide +kernel

theorem part_llllllrlllrrlrlrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.r.l (by decide +kernel) part_llllllrlllrrlrlrrll part_llllllrlllrrlrlrrlr

theorem part_llllllrlllrrlrlrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6f0e369e1bc0db1a731b3358e636b1b0366726b58d8da706b4d69c74c0d69cb91b2d93665b3306b3359369c69b38d0d5a9b3335980d3c9e64794ea1aba66c365c9b34cda43c5c9ad8d3711cb93599b3018
  decide +kernel

theorem part_llllllrlllrrlrlrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llllllrlllrrlrlrrl part_llllllrlllrrlrlrrr

theorem part_llllllrlllrrlrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llllllrlllrrlrlrl part_llllllrlllrrlrlrr

theorem part_llllllrlllrrlrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llllllrlllrrlrll part_llllllrlllrrlrlr

theorem part_llllllrlllrrlrrlll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x73535ac5c9b62e472b0
  decide +kernel

theorem part_llllllrlllrrlrrllr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7d8b9162cd69cb932d1d61ab5968e836b46ad3a5b4878736ab431d2c356cd1b5a1b68e1b4d6c368d9b46c1e5a1d4ad6b175889b5a3b0d69b3583a71b36836c71b361d339c0db471c9b4da36364359c6cd8e706b36686b3668eb06b3968d9b0d9a6cd86d81d4ad6b471c81cacb4d6c5b272e4674b939723072b6662ea4d9c69ad8d19d8e34d9b46c7230d5ad06e3364d8e5c8da5d272e46396c6b46c6cb46ce36366c6c35b236c5b20d69ab50d966972e4e5a26accd39c71b31b2d1ca1ad35a072d335936d4c67337188dcd1d1d26b4e8d6b1d073a8cd3473366e46c33574b4d1b46cdac386a0dad1ad6a836e2d2d51ea52e719a5ce3321ce0d59d2d6c70db23a5351ad61acdb1726cb91723a80
  decide +kernel

theorem part_llllllrlllrrlrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_llllllrlllrrlrrlll part_llllllrlllrrlrrllr

theorem part_llllllrlllrrlrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb573c8b661d436ae96723a0ed4e18e7178d6c6d836cd83a741ae6e47186e35b1ad6835b3636c0e95b638db1c0e746b30ecd86b4dc8d9a733981cd9c6cd81b366c366c3673a1b60d9b1b61b4d6c36c07a35ccc6b583c9d1e48dad8d6c1ad8e8d9ad1c03726669b638d9b1c36c8d97268dd2791b01ae4f48e99b2d91cb1e335b2366cd8d186b35a06e9727336ae470f530f3186ae99c83bd2c4f2035a9d2d6cc4ed88f260
  decide +kernel

theorem part_llllllrlllrrlrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_llllllrlllrrlrrll part_llllllrlllrrlrrlr

theorem part_llllllrlllrrlrrrllll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d3366b1c396d8c35a66cd8c72db10f2746b64ec8365b31b46ccd9a35a1ad93366c46cd98e36731b435b19b358c1b5a63b48e5ad31cb690366c6b4d8366b1b1a6e2c6cccd46b4cd36968d999a86b3636339c536c666a35b1c6a6b62c6cccd41ad35a366d035a5ac9d2e91b2d2d9693a99ae4c1cd86d5a36b42399cc72d1acd61ad98d68d66b06cd8e366c6c35b19b30dc71a6cc396d31cb46ccd3581ad8db0d6cc6b981ab4d4d69a3569a9ab4d435ac6cd606ab4e5a39696a6b4cd439b0da6d10
  decide +kernel

theorem part_llllllrlllrrlrrrlllr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cdb0e39c635366b61c6c6a366cd86d1b366c3706e3346cd98e366c70dc66836ad1b55a1ce1ce31a9b636c39c34d46ccd8d59b1ac366c366c6b61ce0d9b619ce2366c6cd86cd86cd8e706cdb0cdc40d69ad1ad35aa0d5a9ce3334d5a1ab39c65a6ad073839ad56a8668dc669a9acd1b63398e58d99a8738ccd4d5a366c6c72c7363346cccd606b4d68d69cb506b5635ab0e706cdaad0cd0
  decide +kernel

theorem part_llllllrlllrrlrrrlll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llllllrlllrrlrrrllll part_llllllrlllrrlrrrlllr

theorem part_llllllrlllrrlrrrllr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4b5a4d7266b4c36c67267334d1b4cdb18e5a39731ad0369b60d59aad46acd996a87837168d99a9b3351acd36635a6b1acd0738da6d06d636ac3c1b8b43a66d31ce8e1adb137239731ad0e9c74e81b367072cd358e5a6b1acd0db19a6a6ccd1b4b4e58d66836b46b35a06d35a6d0e39d4473358e9c730d69ac6b346d38d98366c6d3683566ac6b335986d35ac0da6ad619e20
  decide +kernel

theorem part_llllllrlllrrlrrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llllllrlllrrlrrrlll part_llllllrlllrrlrrrllr

theorem part_llllllrlllrrlrrrlrllll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b35a366d0d9b1b60d9b1b878c36c71b0d69ad86cd686cd68e6c1b35a36c36c706d8e3983566b31b2d33666b1a1ad3566b4c1b4d68d9b41ad35aa366b439d1e06cdb0d9b0e71c1ad3366366c66b4c3669b3360d69b361acd6835a9aad51ad35a1b4d68d9b0366b1b361b36380db1e1cc6a6cc6cd8d8e63968d986d35a366d0e6c70dc668db1c68d66b46b61b36386cd8cd91b4cd036669a6d8e34e66358738ccd4d4d9b1ad1a73638c6b06ab5a63556ad340
  decide +kernel

theorem part_llllllrlllrrlrrrlrlllr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4e97235a6cd836cd835a6acd661b4d686d35a366d039738e0d71cb46b636686d9b06cd8d99b30d6c6b435a6b46cd681b2e71c0e9749d2ec46d33663a66d306d69ad06b4cd6c63666cc66ccd98e0d99b31ad335a60d69ad1ad35a06ce2d9b46cd87074b93a5c8d99b1b3360d9ad35a0d699b31b36335a61acd8d99b06b4d9a35a6b40d9b16cd8d9b0dc035a6b46cd86cd8d9b06cd68d6c36c706d38e399a1b358da366c6b60d9ac6d1b36360d9c71ccd06cd8d9cc359b360d69ad1b360d69acd86cd686cda366c0d9b1b361b86b636360d99b361b361acd6366c1acd9a366c366c6b41b3636c3636c71a037865b8db0cd1ad8ec33366c6d686686cccd98d68d999ac6b4366c66ccc6b46cccd998d680
  decide +kernel

theorem part_llllllrlllrrlrrrlrlll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llllllrlllrrlrrrlrllll part_llllllrlllrrlrrrlrlllr

theorem part_llllllrlllrrlrrrlrllrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad663566ccd4d4369b560e74639d19a369b61ce86c6c8d669b3347334d6358da6c6b06cd8d59ac1ad8d9ac366b41b363566cc366d0e6d1b81b36359b0d9ac366c6e0d9b1b87303566e38cd4d5a1ab39c696a6ad06b558d6ab5074e8e706d8db0e70d1b635b0e9b439c639c661b638e636668d5a8d69ad1ad0d9b1ad86b1b36370d1acb991cce4d99b30d5ac0d669a6b4c6cb3535a35a983566b4c6cd6986b4d683566a6b34d46e32d354e6731ccc6b3506cd63566ab06d8db0e703566b1b35a1b34d9b06cd8d9b06b4d6b0d9b439c6039d19a5b29b35a36c36c6394db19a6a1b636c370cb9c65366c6b361b361b389ce2c6cd8d8d37140
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrlrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ba64da36c6acd61b835a35a6cd86d86cda3c1ad0dab998da1b661b4cda6b61b60e5c83a66d31a6d98ce66cc6a3a741ada61aad4d99a8d56a9ccd35359a8366d81b68cd91ab358e669a9ab1b33660d69ad835b1b35a1d35a0e719c874cd9a673a36361ad90e66b630e716b31ad1b36366c366b06b538d9b180
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrlrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1e713b23cc7986cd98d7307386d6c9ad0dad9368369d1b363686d38db1b036c6d81d3a366c3636cc6e61b34e6687380f389d4763a35a6c39c36d386e474e369c399a1b63b0396a69d2d6939c036b1b586c6e636723731b390e70763a33a6c74d86c1ccd34d668d99b30d699a69b334d1acd35983569ad1ab535a06d8e8d3731d86cd3587383999d335343599acc7334d6358d66c6c1ad3566b00
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrlrrlrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b6368dc70d98da71b1a8d9b4e1ccd1ae63660d69ad986cd686cda39b06d8dc361b35a366d0e718dc71a1b64da366b46cd8366c6d86d8e0da746cd8db06d8e3980e669a6ccc6d358d9a1b3636c371c399a371c69ac399b4e1ccc73398d603656a7334d35986ccd354e6c6c69a9b8e34d06acd5a3559cb33540e665a9b98da356873a3c34d4d94e9c6d8d8733987334e6606ae5a355a9ad33541b558d6cb4c3a6d580
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrlrrlrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x738d66b61b536c0e66b68d9c0f31d835b46b9986cd636cc359b1acd981ae35ac36c6d1b4db01b5ce31ad90dae64da03cc746cdb1c35b074e86d6b1b50db30d7326d1b368e6c1b4e39c7036d386e9c036c6c6cda1ce31ccf0d1ce370d3646d38d9b46b60e71b36360d6c6d86e386d8e3607336c6d0e5c8dc9a39c7386c78cc35b1ab661ad36c366d06b8d68d9c7381ad35b0d9ad0d9b1b8366d1b361b8c06e38d35365a399b31b347334d60e9b473869b2738ccd46b64da366c6e0da71b0d6c6c6cc6ccd00d9b3471d8e86ce399b83636d4da1b981ad3935ad279306ab399b1a6cccd4356a6b63634e71b869a836ad46d56a80
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrlrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llllllrlllrrlrrrlrllrlrrlrl part_llllllrlllrrlrrrlrllrlrrlrr

theorem part_llllllrlllrrlrrrlrllrlrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llllllrlllrrlrrrlrllrlrrll part_llllllrlllrrlrrrlrllrlrrlr

theorem part_llllllrlllrrlrrrlrllrlrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x74e336d386e7073839c66e63a360e669a9ac6d8e8d6686b6363636663999a8d9b4e1ae61ccd36606ab399a3999a6a6d3635a0395b4cd1b51b963566d335439c0d5a72d1b34d3598db1b1d341b358d5a73341b358d59acb50d6c6cd81ad63559ccc39b4369b46e0374e34dac6d8730e666d8e8d06e666d8e8d1ae641aba718d7330d59ac6b335399a1b36359b035ccc6d46b4d66b0d9b00
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrlrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llllllrlllrrlrrrlrllrlrrl part_llllllrlllrrlrrrlrllrlrrr

theorem part_llllllrlllrrlrrrlrllrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllrlllrrlrrrlrllrlrl part_llllllrlllrrlrrrlrllrlrr

theorem part_llllllrlllrrlrrrlrllrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llllllrlllrrlrrrlrllrll part_llllllrlllrrlrrrlrllrlr

theorem part_llllllrlllrrlrrrlrllrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b336635699ad30d6c6cd835a6b46cd835a6acd61b368738c35a6cd86cd8738c6cd8dc34359b1acd86b3586b4d6366c1b36366c366b0d9ac6d06b358d9b0d698d9b1b46c835a66b4c6cd6986b36366c1b4d8e46acd698d9ab0d6c6d839c46cd8db0d9b0d6369b4738686ccd8d99b0d66cd0d66b46cd8359b1b3361acd686b368d60d99b31b361acc6cd635a3640
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrlrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad93a365b36366c31d0e99ae5c93a0e5b26b46ccd998d6874ce5ac9d036a71ad368365b26b46cd8d9b0cd9b1b868d5a86b4ce71c96ce3926b41b2d3536667331ad0d699acb54d681ad8db0db1b40d9b473637069b36366c35b1ad0e71ce0365b4e31d1ad8e86cb59b18e8d6cc741ad6368d698d66b1d1ad381ab5356a35b1ad06cd8d8d8d9b1b1b30d5ac359ad1ad0d9b1ad1a6cd8d68d61ab51b34e668d6c0d66b1b1ad31cb39635a35a60e99ad31b3a61b36366c06ad368d9b1b360d8d699cc6cd986cd366c1b4d8d9b00
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrlrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb663a3666e38d1b43a5b70c746e2d9b1b463a0d99ac6a6b358d686b8ce6635a359cb1ad036a6d46b4d68366699ccd358d5a1b33535366c6c6c6ce346ccd41ab359a365a66b353581b635b0da6d039b1b36366c19ad35ab0da6d0dc6e0359b331b46b63a1b3666368d6c741ad8d8d98d6c6c6b4c1ab5356a366c6cd81b334d68d668d9b46b435a71a6ccd1acd61b368d6835a69b31ad36359835a66b4c6b4cd6986cd8d9b01ad3568d9b1b360e70d66c6d33986b4d9a1b4d68d9b00
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llllllrlllrrlrrrlrllrrlrl part_llllllrlllrrlrrrlrllrrlrr

theorem part_llllllrlllrrlrrrlrllrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llllllrlllrrlrrrlrllrrll part_llllllrlllrrlrrrlrllrrlr

theorem part_llllllrlllrrlrrrlrllrrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74e8da6e4363731b69c1ae4e66cc1ce8366c673a368d83666cc6d336986b3961b4da39c1b3358d6c6c6b0d66ccc35a6b91b3581b363636c6c6cc0e9d1b93721b86da70db4e0e99ad3874e36c703a741ccd33a746ce1b06d3366399a3966b0da6d1ad0d9b1b1a9b63631b4ccd99872e4e66c8d66b0366c6c6acd8d980d99b4c6cd86b4cd69b0d9b06cd8da6c1ab535a356a6b50d9b1b3606b4d636366c397273391acd61b36360d9b1b3360d666cc6b4cd661ad36680e66cd8cd9b18d96cc1d3366c6738d8c6cb6606e2d98d72359b1ad361b33660e719ccc6b51b36366c366b00
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x732e9d18d7388da6c6c6cd872e4e5c8d66b0dc6c1b363666c0d974e8c6e646ccd68d69ac6b1ccd835a6b360366c6cd8d86ccd9b06cd8d69ad0d9b1b3606cd8d99ac366b0da6b61b3680db2e718d686d99ce31ad06d38d9b1b361b358369c6b4d9b0d9b00
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llllllrlllrrlrrrlrllrrrll part_llllllrlllrrlrrrlrllrrrlr

theorem part_llllllrlllrrlrrrlrllrrrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e713a3b1e61acd9cc1ce1b69c36b4da0d99b38d98366d074e8d9b0d8f31b986b35a1ce03ce2791d98ed30d9ad31b35a60e70dad3686d6c9b41b4e35a70da71ad8d81b4db03a746cd86c6e63730d69ad0e700db1b61b1b63636c6b0e7074e8ce6c7361b06ad668d5a8d5b3346ad98356b1ad1ab58d681b58dac363731b986cd36687383b1d8674e8d9b0d836666ccd1ad1b36361b333699a35b0d9ac6b41ad336635a69b300
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrlrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad635b0d9b1b60d6c6d86d8e0db1c6c73360d9ad8d686cd6c6d06d38d8d9c730366c74cd986b4d9b06d35a366d06b4d59b8c35a6b60da6d1b3681b3635b0e6366c6d87306b9368d66b1b360d6c9b46b4d68d9ac0d9b1b46d31b3636c369c0369c7386cce61b33586d98dcc359ac1b35a35b0d9b1b60d9ad1b61b3636c0d9c6c738d8399ad31ccd69c1ccce6603c719b31ad1ad8e34db1c68d6a1ce370ce71b8635a366c6c66cd8da346b506ccd4cd66b1b0d999ccc6a6b358d680
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrlrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b635a35b0e6356b1ad61b36366c1b38d8366cd86cc6cd6c6b4399a0d9b1b361b4726b4d68d69ad0d9c6cd839c6c6c1b38d9b0d98da6d1b36366c1ad8d8d80d99cc6b1b4e3670d986e4d636c9ac1ad8d8d98d6366c6d1b36361ccd0d6b1ac6b698e580d5b33472b666686ada5356cd8cd06ab6668d99acd0d5b326ad6680
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrlrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llllllrlllrrlrrrlrllrrrrlrll part_llllllrlllrrlrrrlrllrrrrlrlr

theorem part_llllllrlllrrlrrrlrllrrrrlrrll : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b39c35b360d9cc6b3660da6d86d36835cc6d86b4d6b073a39c0da6b46cda1ce3706cda39b0d835b26d1b36366c359ad06d4da35a6b61b35a06b35c366b0d9b1ad0d9ad86b61b3636036c71ad366c36c1b4e369c1b4e366cd86d839c7381ad8da35a6d0e58da6d86d3686c1b336365b30d9b1b86b4d683666c6cb661b3636c35a6b40d9a6b46b3586cd8d9b06cd366c359ad0d9b1b3600d66cd86b61b3636c1b35a36c371873636c398db1c6c1ccd9b1b4399b63835a71a6d38e41b36366c3669ad0d9c6ce0d6c6b61b368738e70369b1b361b1b3639c3435c9b46cd8d686b64da366c6b606cd8da366366c6d1b300
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrlrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d38e6669cccd686b9c6366b3603a71ab359b0db26b680ed3879c0d99cd86cb9c61ad35c8e6cd8366c6b46cc6ccdc701b335b0d978e30d672d1acd9b0733366366738d806e5ce31ad90db2e718d6c80ed387a707335ac6d8366b63681d3a1b719b31ad90db2d98d733035b8c6d1b36366c366b06b9c636a35a6cd86cd6036d386da700
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrlrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llllllrlllrrlrrrlrllrrrrlrrll part_llllllrlllrrlrrrlrllrrrrlrrlr

theorem part_llllllrlllrrlrrrlrllrrrrlrrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7370d8d9c6cd8369c6d3835b1ce1cdb06cce70e66cc1ad368d69b40d9c6cd871b4d68d9ad0e5ce0369b46b358d9ac1ae4da3671ad1acd606b635a36359ac6b61ad3680e5b8e1c6ce39b61b0e5b4e072e4cda71b4e1c1acd68d99b38396c72e61ad3635a6b40d9c6cd1c6b4d68d66b0d66c0359b346b61b36366c1b3366c366b0da6d1b3606cd8d8d8d9b1b61b307335b1b0e66cd8da0d699a6b4cd06b4d8d9b0e5c8d9b1ad86b361b38e4399b19b38d9b0d8369c6cd8d86b4da366c6b41acd8d8d9b1b1b300
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrlrrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738e666b86b9366c0da74738ce3719b435ce31b369c03cc79c0d66b46e38e669ad07336396cc369b46e1b8ce6367301b69b436b935a03b4e1da706cd6c6d0d9ad635a074e86d69b4372d8d720da71acd8d686b9368d69ad1b3603731b6980
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrlrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llllllrlllrrlrrrlrllrrrrlrrrl part_llllllrlllrrlrrrlrllrrrrlrrrr

theorem part_llllllrlllrrlrrrlrllrrrrlrr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llllllrlllrrlrrrlrllrrrrlrrl part_llllllrlllrrlrrrlrllrrrrlrrr

theorem part_llllllrlllrrlrrrlrllrrrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llllllrlllrrlrrrlrllrrrrlrl part_llllllrlllrrlrrrlrllrrrrlrr

theorem part_llllllrlllrrlrrrlrllrrrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llllllrlllrrlrrrlrllrrrrll part_llllllrlllrrlrrrlrllrrrrlr

theorem part_llllllrlllrrlrrrlrllrrrrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6c6e61b1b58dad0dc1d3a336c6d860db98db0d8dccd1b6687383a719b636c380dc5ce8c6b9c61ab64d68d5acc6b435a6b46ad4d681ccba74635ce30d66c69ce31acd635a39c6c1b3358d699b300
  decide +kernel

theorem part_llllllrlllrrlrrrlrllrrrrrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b634d6c6c39a74d83a71ce1b1d38dc70d986d8d8dd386cc0da66cc733986b63635b1b0e9c74e0356c9ab591ab6668d5b3341ab5356a365acc6ad90369b1ac74e3661ce398e66c3669ac37386e61b34d607333668d69ac6b1d3a3606b3359a63666a6a7334d9a35a0d6b1accd6980
  decide +kernel
