module

public import PeakReview.Proofs.MixM1.Part0008

/-! Mixed root 1, leaves 176558 through 195792 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrllrl : start.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8e66cd8366c731b3636c710dc6c6ce70d738369b06e36369c371b1b398d9b08366c6e61ab99a86cd8db1d1b3836669b38db1d103c71b6c760763a369b1b9c53738a1b397326d40ed8ec1dc38e71ce0ea701bc4e5b3731b0ec1cb9b1b841b3635b0b66c4d958d9b1b3616cd89b38ac369c5b3626b1b3635a2d9b1365603e1ce71b361ccd9a0770d9b86e36341bad8738e70e69b63580edb06e70d9b1ce1b5a807670f38366e1d3b06b4da1b38e36710f4ec39d079c6e06cd8f31b9a0d9a6d8d686b66a0e71b86d86e363a601cd8d8b71b136c7168da6b46cda16cd8e6c31b358d6c2d9943665b389b46e362d9b1369c5a06e5b38c9b8b66c7246b56356ce2d940e5ce389dd3846ccaad9b154d5732a80
  decide +kernel

theorem part_lllrllrr : start.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36369b0d5cc8d9b1b46ccb6718366c6cd86c6cd8d36a0da6c749ab951ccb69b13999b38a1ccb58d729ab9503769b06e6a1b9b3636836d8d9c41b39b1c9b0e6738dc3670d81ab94d8d9c5b389cad0d99b5306e9e474e839565b2c6ad5640
  decide +kernel

theorem part_lllrllr : start.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.l.r (by decide +kernel) part_lllrllrl part_lllrllrr

theorem part_lllrll : start.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.l (by decide +kernel) part_lllrlll part_lllrllr

theorem part_lllrlrllll : start.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x76731d0dcc746e6c37341d38db389b941b3663683b4c74e36c7436730db1c0dc738e9c367381cec6cd837636703c76366d0736c6cd80d6cd8e46d9b1a1cd369b61b360d9b3636700dca6d1ccb66c6356ce21b35ca6c06d9ce1ad836c6d8735a36b06d3a36b1b41b3369b435b00db36389b6c646b6c4dca71ad9c68db321b386d23c9b369c36c39035666e38b664e56a1b2d90
  decide +kernel

theorem part_lllrlrlllr : start.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x739c74e1cce0dcdb06e6e0739b360e78d9b601ad9b1c8db4db0d0d9b1b34d9b0d99cc06b94da356cc9ada64359b40e7339c367306e6c3730de39b41bc7380db389b946b66c6cd87236cd8d03669b94da1ad60366b369a399ad0e46d8eb1cb36726c1d8ea0738e6cd1d8d9b03b1d3668369b34d984d9a6cc6cd34d9b186ccd93669b21ad48e71d8d9b0ec6cd81d8f0ec6cda1d8d9b406d36366c6cd86cd8d9c0e71b361b34d9b60d9a6cd806ad3671732366c72738d1b4d8e4da6c68366b1acb65c900d72746b5636ca334e6b9586c472d9356cb64c6b3666869b20dac65ca6ac6cd8d8cb5ad87135a574a1b2d0
  decide +kernel

theorem part_lllrlrlll : start.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.l (by decide +kernel) part_lllrlrllll part_lllrlrlllr

theorem part_lllrlrllr : start.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d3665ca3a6cad943b1c3666cd86c6ccd9b0e561d9363a6c0
  decide +kernel

theorem part_lllrlrll : start.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l (by decide +kernel) part_lllrlrlll part_lllrlrllr

theorem part_lllrlrlr : start.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74d8d69ab0ec760e5b386c6ccd9b0d86d8e9b03b4c738e70d9ce0d6c474e67386cd8721b67386b60db1d1b70db06d4e8db3a31b9906b366c36c0eb63874e8db1d0e66d4e0d6c701b6c53728db398c9b5b141b2d598e86d9b1b44dad8e23c9ce3a70d9b0da46d9cc6d8720d9a6e94da8365b2740
  decide +kernel

theorem part_lllrlrl : start.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l (by decide +kernel) part_lllrlrll part_lllrlrlr

theorem part_lllrlrrllll : start.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36359ab0d9b1b360b5a6cd86cd684d9b1ccb4e5686b36685acd9a36c235a6cdb0b9c46b4e66d8db05b39d086ace568d996735b0dd0b71c416cd58d9ad8b0d6c6ce5609ad636c2dc71366c5b388d9b1b361b36366c16b368d9ad09ad98d68b66c43996a72b46b4d9b0dad0b6b1c4da6c5b3882e65a6b1b362f135a1b34e659a84359ad86d16e389b4cb946cd8d9ccb50da6b60b66b46e13669ccb5395a86b6616b668da20
  decide +kernel

theorem part_lllrlrrlllr : start.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e39c738798ec780f86e71b361ccd9b00ebc781b8dc3b8761dc38ee1c075e38366c6e3781b9b86c3b639c1e71803ce39c399ce06b9c78f0366c6d8da1b3636a6d01d7386b60e71ce3c706ce366c366cc079c6db1b0f41ce39791e037c3c3f07c07639b383a73983ad8db078da6d076c7439b36035cd8c6b9c46cda70db1b1b3839c9b3639803ce39c39c7381ccf1e1f0f40db1b47a70e68e9cc1b4da35ac6b400
  decide +kernel

theorem part_lllrlrrlll : start.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lllrlrrllll part_lllrlrrlllr

theorem part_lllrlrrllrll : start.l.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36395a72b50d9a6cd82d9b1b361ab6684d9a72b4e561ad985ab668e88d9b361b685ba389b668da2dac711b36366ad436c70b6c6b61d3b04d9b1ab535a1b363616cd8d66b0d66cd821cad395a365c96cce62172b4e56a39d1b1729ad366c36b42db4710d9b1ab395a826d8d8b67136c716cc8d9b1ad361acd869b36366c35b3609b3366c3668b66cc6d610d59ac6cb92d7242e56a72b1b366c36b42dad1c4d6cc6d16ce21b3395a6ac10
  decide +kernel

theorem part_lllrlrrllrlrlll : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c35a6cd82d66cd86cd9b04d6cc6b585b4da2366c6cd8d6c361b3639c7305b36366c366c6cd826cd366c3666d360b666cd1ad4436cd86d85b6389b4d8b6711b363669b0d9b1acd82d9b1b361ad366c13666cd1ab6616b536882
  decide +kernel

theorem part_lllrlrrllrlrllr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8e6c7386c366c73360d66b46d8366c6cd86cd8d9b06ce0d99b361b3366c1b4e1acd98d66cc2369b1b4d8731acd9a366c6cd835ac6d9b035a6c6d3606e70dcc39c39ad3686d9b41b4da06b4d6359b06cd8e6c3635a6c6d361cc3c9c6c6d9b0dce0e70366c1b36399b0d9b1ce360d69b0d9b1b361b36366c10d9b1b361ad9b0726cd9b0dad09b36636b0b5b31b446d36398e71b6368738da706d360d9b1cce635c8d9b039a70d9b1b39c37236706cd8d69ac1b2366c6cd86cd366c1a9b34d9b0d99b36082
  decide +kernel

theorem part_lllrlrrllrlrll : start.l.l.l.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lllrlrrllrlrlll part_lllrlrrllrlrllr

theorem part_lllrlrrllrlrlrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x78b9366d86b6366c16da366b608ee85d89bc70de70ec0d9b1cd8ec3a60cdb1b46b6366c10e746e85b389b366c36b0b6d1c47636c3b1b60b9d1b84d9b1b35a1b36359ac16cd8d9b0d69b36082
  decide +kernel

theorem part_lllrlrrllrlrlrr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cdb1b71c0e4f3a135b1cce71b81b3639b1ce1cc1ba361b4d730d9b1b360e43a7986dc6db07360d74da36c6d83674da01b31b8de31b6c70347743c36c6b5b06cdb40f4f307706d8dc8d9b1b360e66cd8d9b00d9ad86c6b68d879c3c86cd8d9b0e6cd836c6b61b0e6ccd9b0d6cd81cd6cd86d600d69b347368399cdb0e6c1e3366b635b0769b406e3639b0e6369b61b1b8d86dad1d837301b36036c6b61b36366c16d8db0e9ad826cd8d9b0d99b360d3669b361ad9b046b63c66d30d9ad1b3c69e20cdb1b61b363672d04dc9c6e636878d69ad86e839ba383c6b366c36cd078db346d01ad358d9b1ba31ce391ce398e71c81b31b358dc9a78dac70e720d9b1ce2d4d5a0d02
  decide +kernel

theorem part_lllrlrrllrlrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lllrlrrllrlrlrl part_lllrlrrllrlrlrr

theorem part_lllrlrrllrlrl : start.l.l.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lllrlrrllrlrll part_lllrlrrllrlrlr

theorem part_lllrlrrllrlrr : start.l.l.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad39c5b88f1726d8d6d0e4da6d8439969ccb51b6368b67136b1b16ce20b59b2d1ad366d173886cd8e56732d04d9b16ce26cd8b6711b35b0db343936d1b6136b1b616d3621ccb5395a366c5b389b362d9c41732d39968db1b16ce26cd8b6710d9b1ccb5395a08
  decide +kernel

theorem part_lllrlrrllrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllrlrrllrlrl part_lllrlrrllrlrr

theorem part_lllrlrrllrl : start.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lllrlrrllrll part_lllrlrrllrlr

theorem part_lllrlrrllrrll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7736c1b9b076366d87360ed86cd8d9ce01ccf30e67983669b361b8d99b3600f87c1b9e0766c6cd83c6cd8d9b03b636c1cd9b1b3603acd9b0db074d9b31cd0766cd86cd9a0ec6cd68d9ac0366b361acd8d99b06e36c7436c6cd86cd8db01b36c3669b360d9a6cd86cd371b003b6c36d83d1b3637606d6c6e80d9d1b86cd8db636c0d9c6ec7007c3e0fc1f603b361cd6c6b6079c39b6360766cd86cd83b1b36366d03b3635b076366c6b407398d9ad86d8e0e726cd8e439b46cd8d9b06cd8d9b0d9b46cd81b8db1b60d6c6d1b4d800
  decide +kernel

theorem part_lllrlrrllrrlr : start.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f1c6ec3e0738d746e03ce1f0f81d8dce0e6d83ce1cdb1b607636d3680d9b8c6e47398e6d86d8e0da7363900f38e70e71ce079c78f039b46c76373839b981b4da35b8c6b7100
  decide +kernel

theorem part_lllrlrrllrrl : start.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lllrlrrllrrll part_lllrlrrllrrlr

theorem part_lllrlrrllrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x768d9b1b3639b61cdb00ed1b363c71b8dc0366e3c1b3674e86ce703674ec39d0e761ce807678f0366c73b0e70eb61b6c1d6c36c00
  decide +kernel

theorem part_lllrlrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lllrlrrllrrl part_lllrlrrllrrr

theorem part_lllrlrrllr : start.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllrlrrllrl part_lllrlrrllrr

theorem part_lllrlrrll : start.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllrlrrlll part_lllrlrrllr

theorem part_lllrlrrlr : start.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c3ac75a1d8eac1763b0ec7608d9b1b361d68dcb43b32c771b16a0bb1d61d8ec10d9b1b361d8ec3a760ba746c46ccd9b0ec7561d8e1763b0e708366c6cd874ec39d0b71b11b36366c3b1d874ec173a370d06cd8d9b0d9b16cc8d9b1b361ce362d9c40
  decide +kernel

theorem part_lllrlrrl : start.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l (by decide +kernel) part_lllrlrrll part_lllrlrrlr

theorem part_lllrlrrrl : start.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b66c7339c0db363a76039b3639c6cd81cd9b1ce39c03b363673079c738366c6cd86cd9c0769b437339c1ccd9c366c079c738738e703ce39c1b3639c6c369b1b4da03cce70d9cc1b9c738366c6cd86ccd9b00366c6cd86b36685acd9a3689acd9a368b69c46cd635a72d0d9b1b360b66c6cd86cd366c1359b1ccb5399686ccd9b05b34d9b0d6b086d2b94d8d9a6cd86d45b58e26d4ae503b66c6cd81bb3635b01e3b398d9cc0f1d9ce1b39807639b3986cd8da0db35b0da60eb98d6c1b39c7383666cd86ce6079c367339c1b398db006d38b993958d9a6cd86b585ad8d89ad638b6990d99b2b94d80
  decide +kernel

theorem part_lllrlrrrr : start.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0ec761ce85ce8d88d9b1b361d8ec3b1d82ec761d3a10d9b1b361b32e51b36366c3a761b85b8e20d9b1b361b38b991b36366c39d1b16cd886cd8d9b0d8d9b1b361b32d40
  decide +kernel

theorem part_lllrlrrr : start.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.r (by decide +kernel) part_lllrlrrrl part_lllrlrrrr

theorem part_lllrlrr : start.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r (by decide +kernel) part_lllrlrrl part_lllrlrrr

theorem part_lllrlr : start.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r (by decide +kernel) part_lllrlrl part_lllrlrr

theorem part_lllrl : start.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l (by decide +kernel) part_lllrll part_lllrlr

theorem part_lllrrll : start.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d3398e668db1b61b36c1cda3706b366c36cc35b361d035b63398e668355b38dc3a711b996a0e5a73346cd9c368dac70d9ce1b46d8e06e5a6a1ae65ca36839c66e31b633987363366c6366c69b36306b366c36a1b2cd9b1b83659b363b035a6cd06cd8d9a35b1a6b31b5360da9b50d966d8e86aba46cd3581b39c6369acc366c6d360d9b1b8c9b363a710d738746d9a386ce3661b3635366c6a0d6a6b46b64ea1b4d8ea741b366c38b5a6cd86d135b6361b616cd69ac35acd0874ce4e64d5a9e32db1900
  decide +kernel

theorem part_lllrrlrll : start.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a36c744d9b1d38e60d69ad1b98e8d9ad35a1d0d9b35a70f380e1b36399ce1b39c1b360366c7389b36351b3635e70f306e9c1b0d9b1ae9c3b0e60366d3686b585b366c366b426cd68d6c2d9b361b35a11ccec7435ce0d6da68eb09aec7443731b46b4da35b26b4373882da6d1b53686b9c46b5ce1b9836d342d69b4daa1b366c136b1d85b366c35b3421d38e9c39c7383b196d6c389d38b6b46d8413726d1b94da1ace9c6d3a1b41b361b9536a8e9c5ad68db09cadb1b610e666c72b6c744d74e2086d8db0b66d1ad84db1d16b58db08da6c6b535cc86cd731b39c05b34d68d5ca732da710d69b35a826cda6d0d9ae637302d66c72b9c4d5ce21b34d7326b5040
  decide +kernel

theorem part_lllrrlrlrl : start.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b34b6cd1d86ce1d38da704d973398e67308d696ce39c3a71d3826cb969cc90d9cce70d9cc1ad69b05b3a71cc6b0d9ab42366c66cd8db06cd8d35a6c6cd81b1cce98e56a16ccd8d99b30d99b1b3660e63666cc6c26b66c3ac366cd86b6683ac746b4dac0d5b5a29e8e2d9cb9c399ce076843a66d638733a706ccd8d9b30d7282d9a9ac6b64d61d38b6c7446adc53672e6399ce07685ab58da6d0db086d638d9c369c6ce0d9abb1410d5b26b4d1ad9361ab5935b235ac9ad906ad54d69ae61b33670d86d685ad399c8d9b0d6c20
  decide +kernel

theorem part_lllrrlrlrr : start.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2ee1d84d763235974ceb1d0d9d3826ad69b44356c9ad46da6c36c23b1c5b2752e473398db19b63b039c6c6ccd98369d09b2d356a367663b06ba706cd366c366d19b3630d6c6b4d9b1a06b98da3671b63361b3a3669ac0435c9ce31ad9366c686b4d68d6c9ad06b363535a6b1b4d9b30e20
  decide +kernel

theorem part_lllrrlrlr : start.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lllrrlrlrl part_lllrrlrlrr

theorem part_lllrrlrl : start.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.l.r.l (by decide +kernel) part_lllrrlrll part_lllrrlrlr

theorem part_lllrrlrr : start.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d6c6cd8369b361b5a0d9b1b361b36366c1ad366c366b60366c69b36366c1b3634d9b1b3606cd8d366c68d9b1a6cd8d0369ad86b686d8d86cd9b0dac36b1c1b36366c35b1b360d69b361b35b0366c6cd86cd8d9b06cd8d9b0d69b3600da6c66d8d8d1ad35366cd8369c35a6a6b4d1b53681ce2e64dad1b1ce1b35a36d0d9c0366c6cd86cd8d9b06b4d9b0d6cd06cd8cd9b18d6c66cc1ad366c635a6cd8d0d9b1a1b366c36c36c70d9b386d86d8e0d9b19b36366c1b3634d9b3606ce718d9b301b5a3a2d9b135a9ad346b536874e2da744395ca6b4dac3a4da6c7480
  decide +kernel

theorem part_lllrrlr : start.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.l.r (by decide +kernel) part_lllrrlrl part_lllrrlrr

theorem part_lllrrl : start.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.l (by decide +kernel) part_lllrrll part_lllrrlr

theorem part_lllrrr : start.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38d8d9ce3639c6c1b339c6e1ce3701b66c6cc366cd8d9c06b9c6c6cdc0f3398d6c0dcce61d9c6ce00dd91b6b07386cce6731b360d9b1b36366c0d99b8d8d9b06cd8dc7386cd80eb4d86b66c1d9b1b0d7363600e66c766c373360ec7683ad1d9b074ec06db0dd0e6c366ce36706cd8dc6e1b3606d9b0d9a6ce36701e66c365b36360db361b3671b0036676c70ed383ccd98759b03a67663b01b363b31d987663b306cd81aeb4766c1b8754c3667663b30ecc7660d9b00
  decide +kernel

theorem part_lllrr : start.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r (by decide +kernel) part_lllrrl part_lllrrr

theorem part_lllr : start.l.l.l.r.ok :=
  Work.join start.l.l.l.r (by decide +kernel) part_lllrl part_lllrr

theorem part_lll : start.l.l.l.ok :=
  Work.join start.l.l.l (by decide +kernel) part_llll part_lllr

theorem part_llrllllll : start.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1bc4d69d2d1b31ad8b5b1366b168d69d2d036cd8b535a399b385ad8c9ad2d41aacba569a6ac0
  decide +kernel

theorem part_llrlllllrll : start.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74ae94d68d6b1749b358b46b50
  decide +kernel

theorem part_llrlllllrlrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1accd5d4b271a68d99ccd0dacba959a2ba519d2e9399738d167a946c7a5a38e636ba2d7447a5a1ce0d68ea5abc9648dccb9c68a3a958747549add2a628dd2a1ad435a9ab661ad355aa8d0
  decide +kernel

theorem part_llrlllllrlrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8e9acd68675330e66c74e39835a5a66b3399d1a3a3ad618e9686ad98d6a6cb50e93aa94e54f15a366d1d19b1b636c399ce0d9b18d73319d21b339a68e761b1ce33751341ad98d56ab41d3a2b34d5b346d368674a6ca72a356a8d1ab663ad43a4d46b535578ad350ce94d41b398eaa0
  decide +kernel

theorem part_llrlllllrlrlrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd6a9534d969b3a54d36ba499aae58b4c6b42ea4d6a946ce950
  decide +kernel

theorem part_llrlllllrlrlrrlrllll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ae633a4d6746ccecc1ad86ab59626b628d6ba4ad0d7266ce70da1c6ce631b335b343666cda0d66b0d9a5ad1b2d668750d5d1acec1ad1ab5486b4b3b19ad98e8747549ae928355b354c3555aad6a62b3aa54c4
  decide +kernel

theorem part_llrlllllrlrlrrlrlllrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1acd9a35a8da9ac6cd86cd95a0d6d235aad24d696cd4c53696a6cb59a19d275528e956a8d9b1b361cb93366a86cd8d9b0d96e272e46cd81ad8cd99b1ad06b4d634d9a6b472ad43a1cb4cd9a35aa366b1b361b35835ac8d6ad246cb669b0d96cd8d8356c356b51365a6cb568646ba54b66e2ce51d0b4ea53556b4d4c560d6aa8
  decide +kernel

theorem part_llrlllllrlrlrrlrlllrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1acd6c574a368f519b1b3638d6935b146cd950
  decide +kernel

theorem part_llrlllllrlrlrrlrlllrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad366d8369b360d66b0db1b61b4e1b36c36c6d06cd399b06cd8d69ad0d9b1ad35a0d69a6cd3503699b1b4dc361ad86b4db1d835a6d8db0366c6cd8365a9ad31ad93666d075036c6d8758e1b636c36cb647606cd86cb99a33965a69b363593944752e9c726d8e398751d520d9b361b366c1b361cdc36c6d60e71b4db039c731ce39c0d9b1ad35a1b635a6b41ad8d9a366cd806d8dc369c371b61b63703699b63835a6cd86d366c1b36366c1ad3666cc35a6ccd983669b3406d8db0e5b1b65b20db1b61b2d8e5b0366c372746c6e58d788da61ab646cd8d9b0e599a366c6cd86e2cd9639660d5b20d99ccd1d1ad8db0ec70db1cb61b65b23b0365b343569a66cd8d5a36440
  decide +kernel

theorem part_llrlllllrlrlrrlrlllrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlllllrlrlrrlrlllrrl part_llrlllllrlrlrrlrlllrrr

theorem part_llrlllllrlrlrrlrlllr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlllllrlrlrrlrlllrl part_llrlllllrlrlrrlrlllrr

theorem part_llrlllllrlrlrrlrlll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlllllrlrlrrlrllll part_llrlllllrlrlrrlrlllr

theorem part_llrlllllrlrlrrlrllr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d3c8cd358e5a673334d1d4cdb38cd1d41d3a1ad64bd446cc35b0d99acea318
  decide +kernel

theorem part_llrlllllrlrlrrlrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlllllrlrlrrlrlll part_llrlllllrlrlrrlrllr
