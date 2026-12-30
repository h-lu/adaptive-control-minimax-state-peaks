module

public import PeakReview.Proofs.MixM4.Part0082

/-! Mixed root 4, leaves 1630765 through 1650179 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllllrllrrllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b663366cd8d9b0743a7998636cd8d1cd9b1ce075a3b366c06d9b1c8eb50399b1ce1b8f05b3636361b36398e66c34d9b1b361b3606cf0d9e0e678e0b5a6cd86cd684d9c6ce1b361b36366c366c0733634b71ce1b8dc13671a6cd8d6c0e6c6c6c97339b0ec67309b3636364d9b1b361b3601b32dc71366c65b36388da6c6d360f1c65ce39c349cd367300dd4db3438e986b636635b0d3671ad86cd836cb46b66cc0d9b1b361ad366c1a733670d9b1b3606cd9ad0cda6ce366c036669a99b336636c6c31b36366c364d9b1ce36706cd81d4d6ccd90db3346b69b363600d9b199b398db0c6cd8d39b1b06cd8cb66c6d1399a78db01cce6364d366c68d9b1a9a6cd8d900
  decide +kernel

theorem part_lrrrllllllrllrrllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_lrrrllllllrllrrlllll part_lrrrllllllrllrrllllr

theorem part_lrrrllllllrllrrlllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad8ce6c36cc366c6d1e38d86b66c6b603b26d9b06e83a7661e5c8eb6c701e3b46c76275b363601d2f23b3340d76496cd8f384d9b1ecd83b0356c9ab99b0356c9d40
  decide +kernel

theorem part_lrrrllllllrllrrlllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3666cd8763b03b36366c371e1b3603b31dad0766c6cd879c3c780366c6cd86ec3ce06b638e6731b36074e71ad1d8ec0eccd9b1b3600d99b36366c1cb66c6ce36701e636c71cce70d9b1b3601b3366c6cd835ad39c7380ecc6ccd731b36366c01ad9b1b0d6ce35b1c0e9ab71c6d1b36374035b36366c1b5a6ce39c076635738d8d9b1b360035a673398d9b075a6c1b3636399cc6cd836b4da0766c6d0e8db3635b0741d8d9c733987670f38dc03b36366c366733980ecc6da7336701d9b1b361d39c03c71e38738d86bb38d9b80de7406cd8d98f38761cc1da6399cc6cd8771b61ce0f63b43a7403ad35a399b1ccd800
  decide +kernel

theorem part_lrrrllllllrllrrlllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8f878366c6c78e360e9b36366c3cc78e0766c6b47336367300d9b1b1f0e1b4b99b0365b361ae671b381d365b38db0d9b1b01ba8ddc2835b361c6ccd9b1b360ecc1d9931d399cc763875b0ec0ecd8d98e67303c715aa0
  decide +kernel

theorem part_lrrrllllllrllrrlllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrrllllllrllrrlllrrl part_lrrrllllllrllrrlllrrr

theorem part_lrrrllllllrllrrlllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r (by decide +kernel) part_lrrrllllllrllrrlllrl part_lrrrllllllrllrrlllrr

theorem part_lrrrllllllrllrrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrllllllrllrrllll part_lrrrllllllrllrrlllr

theorem part_lrrrllllllrllrrllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d3d0ec75ad80da6b61cec0e7466d8e781b8f03a5d98e1a76668e734e7035726cce9c0d99c9ad903a7585cee09d8e9e09b62f11b4da366c35b31b41d5a3c71e1e3838ecd9b0738e70f1e1e3c063b1db0738e4e71e8f01d0ec9d91cf0e4e761ce06753c71c88d5b1b38d86b66c36731b3606d3a399a6cd81b363671cc35ce00d69d15ae4adc51aaec5cd8e495cd68a0
  decide +kernel

theorem part_lrrrllllllrllrrllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e4ba7686b0d66ab1ce5706b3561d39ad0db03d331b2d8e9b339835c5d8762db360396c7399b1cc0d95ad1b36362d99b381ab355a03974c71d8ed83b1d6c0d6c7473c06d3743a6e8359ae2e1b4dd0366d361d3a39ad8736c01ecc66da6c3a1ba4366c5d1e6c2dad06ce2e36d85b581d8ba3a76c0db171e62dac06d8e2d9b1b136cd873398d9b3603656d8e26da366c6d80d9c696b986d36358b59b6381b638b6cd0d9b1b3616ce71cc00396b4d9b0e9b660e61acd58e6ae0db1b4d839b36741b701dd1935b1b9c66c1cba3a5b5a06b35c365a6cd3606ae53674355b389ae4dce03571aada00
  decide +kernel

theorem part_lrrrllllllrllrrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrllllllrllrrllrl part_lrrrllllllrllrrllrr

theorem part_lrrrllllllrllrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrllllllrllrrlll part_lrrrllllllrllrrllr

theorem part_lrrrllllllrllrrlrllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74eb433713b3369b079b81d8e0d9b1b1b16cd89b364cb5b31b446d8d8dc6c36c6c6d8d81b36364dc7383366c66cd8d686366c69b36361b3634d9b1b01ae4b5c9368d996d326d036d986b61b8758db3390c76ce1b0dc3b87703b3366361d99b31b06cd8d69ce01b362e9366c5b36239d873b0679b609b36366c370e4d9b8720e569cad46e362e9371b16e38839c6e386db0f0e6b661b701b36359b34036d36c370ea61b4cb6369c5b83571ab83599ad3616d37381ad8b66e035969b38d9b81cad8d95b01b2d3c761d3b06b6c359b0e740da65c72b86ae3561ad98da2e6cda0d6cc6d16db039c5b686ce2dc06b36366c36c65cc9cae51b63639b0d6cc6c78d800
  decide +kernel

theorem part_lrrrllllllrllrrlrlllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74ec33713b1d1ce1d8ec3b1b60367169b32e646cd8b9366c6cd86c5b3621b36395a72b941ad8d9cc366c6cd80e71b1d636c31ce39c3b3879c1ce06b4e56a39726ce2d9c4366c6b4d5a0da6b61b36366c036cd8e9d8706acd35a369c5c74cb1b633560d9b1b361ab4d8d9b01b2d366c738dc0d69ad1cacd58d59a86cd35b0d9b1b3600
  decide +kernel

theorem part_lrrrllllllrllrrlrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrllllllrllrrlrllll part_lrrrllllllrllrrlrlllr

theorem part_lrrrllllllrllrrlrllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b33663a74366c6ce1cec0dad35a1b666cc0d99b31b36366c1b336639c6c6cd81da6c36ccd9039e1d3c1d66b46c3b366c36073c731ce0e9cec39d80eb4d98d9b07666cc6d9b003ad36cd81d6c9b06cd9b1b360d69b06cd8d9c3ac7660d9b1b361cecc0db3635a1b366c6cc073c3b1c3b361b839b70758ee0766c6cd86e0db66c3600
  decide +kernel

theorem part_lrrrllllllrllrrlrllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x74edc0eb1dc0ecd8d9b0dc1cdb361b03a78d9b0f476c0758ee701d9b1b361b36399b039b36366c3c75a00db33661acdb36073a1b4e39cda0da5b6c0d9c6d86ce3701ad9b0d9738d9b1b0359b36366c1cb9c6b635b00ea6cb66d381b6672397366b400eb1dc1b6668f06d9b0e781d8ee703b31db039b36366c39d81ce6cd873c01b36cc35a6c39d83699b7074b706ce38d9c7035b363661ace6cd81cec1ad3371ad35b03a5b366d80da6c735cc1b4e36d800
  decide +kernel

theorem part_lrrrllllllrllrrlrllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrllllllrllrrlrllrll part_lrrrllllllrllrrlrllrlr

theorem part_lrrrllllllrllrrlrllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1bb46d86c74eb0c359b1b346ae3570db66361ac1b36366c3a65e1cae1cae35700e5738e7436e46b61b81b3635a395c6ac6b360d99b361ab8d70d66b00f31d8738769b60ed3836cd8d6c1b3606ce639c39c73876b1b0ece01e638e70ed8e1e7078e0e719b361ce3a639b00
  decide +kernel

theorem part_lrrrllllllrllrrlrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrllllllrllrrlrllrl part_lrrrllllllrllrrlrllrr

theorem part_lrrrllllllrllrrlrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrllllllrllrrlrlll part_lrrrllllllrllrrlrllr

theorem part_lrrrllllllrllrrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d9b0e70ecd31d9ac6c0e6ccd8d8766c6c6d80db466b3586d8dc0e71d8e1db361b0db36073c3b1e0ecd8d9b0d86d69b361b01b6cc35b0dc399c72c72cd60db31b6cc1b86ccd8d9c783971cb803659b1b3366361d3b2d06d3366c3a1b8eb30da9d41e70f30dad35a1b6cc0d99b31ce1b33663706da6c36ccd980dc731e9c3cc1b66c39c3ad31db1c00e6cd8d8e61d9b1b1b360798d9b3873cc0ecd8d9b0d9b3601d366c6c7b0e0ecd8d9b0e66c06b66c365ad839b2d835b46d681b3366c3a35a6b46cd8d9b06da6c0da66cd87439b336361d9b1b1b606d94ea80e99b6c31d31d8e8e9c1ab5366c395a9b0d9996d326d35b0366c6cd81e99a3559cc72b3c61b332e39c1acd8d66ac06cad569aad14dab370a0
  decide +kernel

theorem part_lrrrllllllrllrrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrllllllrllrrlrll part_lrrrllllllrllrrlrlr

theorem part_lrrrllllllrllrrlrrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738e70e9c766c3ce035b1cce7039366c6cd86b69836731cce706d373066d8d6c368371b1b4e1adc35b839b386e0738d70d9c6cce0736c361b36366c366c6cd81ce39c36c6c6e360d9b1ce39c0dc6c366c6cd86cd8d9b00ec71b668ecd81b639b3681d4eb439d06c9b35a36a356cc6d0738ec7839c76c3b035d3874ce9d039366b1b3586d3366b406ada3996e7039b36361cdb386c0d69b4dcc1d99a39b3636036b46b34e6686e668d66c836ad1b56a1b0d66cd1ad36c371a6e3606b366366c0d5cdc1ab707366c36e06cb738355b9c0e738d70e7072dce01d3a36c6c69d0d731b61b3636c3718db35a3601b36b43706cd8d69b360d66cd1ccd8e66c00
  decide +kernel

theorem part_lrrrllllllrllrrlrrllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x738ecc6da0f31b61ce8399c6d939a1b38eb1d9c039b86c366d8e86ce9c1b35a366cd0399e38738ecc6d81ce399cc39c6d3681b8d86ce9c36738366b46cd680e7466767383b37036cd8d686cdb380d6cd86b39c1d36ccd01caec395d0d9c5b66c1b38b730365761cae86b62db360d716e60359ab946cd8db0e71ce1b1d38d81ab5b0d6d8366c696ccd9c1b8d8b66d8db001d8db30dc374636cd87366c1db360ecd81d730ecd835b363686ce6cc035c6e1b2bb0e576072b8d70d996d86caec06d68d66cc35ad46d8db0e6731b1ccd800
  decide +kernel

theorem part_lrrrllllllrllrrlrrllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce3b1d839c78f039c6e3364738e9c9d340dc70d9b1b3b1c1b358d9ad0366ce1ccec707335c399cce06cc6b635b0d9b1b3580d6d986cd873a1d636ccd0f06e70d8ec760ecd86d9b06ccd8d99a6e01ae3c395c6ac35761ae1b638b6c3665b80db1b361b5a366c0770ec3b31b60d6d986cd873ac0e69c74e1cd9c370ee1e700d9ad686e0e66ce1ccdb4706cd8d9b00
  decide +kernel

theorem part_lrrrllllllrllrrlrrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrllllllrllrrlrrllrl part_lrrrllllllrllrrlrrllrr

theorem part_lrrrllllllrllrrlrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrllllllrllrrlrrlll part_lrrrllllllrllrrlrrllr

theorem part_lrrrllllllrllrrlrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e9d8668dce39c39c60cde28f29ce39c3c71d98db603669b346b358ec6c07666e30d67387363c741b35a3671b3601b8b4ec7473878ec39d80ec6d8673b0c74e39c3cc761ce01d8db0e743746371ce1e669ce36073ac0e71d98db81d8db0e741d3b0ce71b36383c74e1d99b0ecd8036d36c370e9878aee1dc1d3b41b6c36730e7400
  decide +kernel

theorem part_lrrrllllllrllrrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllllllrllrrlrrll part_lrrrllllllrllrrlrrlr

theorem part_lrrrllllllrllrrlrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73b0db31adcc0d6c7435c6d9873a0d9b8d69b60735706d8ec0e71ec3c1ce3b386db01b338e7273439a786d939b301cd8d87336c6d8366d8e8359b346b36680dc5758f0d586cad8d996dc0d56c732e0d95b46b2da0d5b1ab61b4d581d636ccd0ce7463b3879c1ad8d69b075b0ecdc0db31adb300e56e1abc1cae395c1b32db0e5760d9c5b6c1b38b6e01ab636c6e1b3636c0d69ab947336366c399b1b1cd8d800e9c6db0e874c6b3b3439c1cd5c39ae0e6ae0db46d81cb66731b661b0d56d1acb5c86ccb6b0d9b16ce66c06ab68d96b906ad5b0d9c696ccd9c0d66ab500e9b61cf381b58d6cd0738dc1a9b36368d6c1b368dc6d0d5b1b660e6a73439c6b51b0d9b1b1b36073a2b4da5359d4574a6ca0
  decide +kernel

theorem part_lrrrllllllrllrrlrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e52e99d8f06b63872d9b330dc7506e71b06ab0
  decide +kernel

theorem part_lrrrllllllrllrrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllllllrllrrlrrrl part_lrrrllllllrllrrlrrrr

theorem part_lrrrllllllrllrrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrllllllrllrrlrrl part_lrrrllllllrllrrlrrr

theorem part_lrrrllllllrllrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrllllllrllrrlrl part_lrrrllllllrllrrlrr

theorem part_lrrrllllllrllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllllllrllrrll part_lrrrllllllrllrrlr

theorem part_lrrrllllllrllrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ba2b69c6b68ecc1cc6e3ac3706b92d6c66c6b66c1ac1ab0eccc79c6c6cc19a7336cd86b7036c6d874ec0d9cc78dc1cd63b1b0399ce1ccdb31b60733a6371cc3672c78d603a761b1b2766c3cc3666cd8d9b073339b360359b61b3361b66635b3636601b6636d839d0e7463b361b8766d83b36079c36365b36366c1b33600e746c726cd69b360dd07636c39d0e718d9a9d8d86cd6c733601e9b661ba1a356b6cd83666c3b4c766683b2759a1b003d98c997b8d8d9879c6c6cd81d93b30753b330c3b9c738738d835b39c39c7380eb4c7719b03b33479c6c6cc1b80dd4376510
  decide +kernel

theorem part_lrrrllllllrllrrrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d4ee3343335b33661acdb36073a1d98db3360dc1d9ac6c36cd83b8760ecd8db606e6c6c1b3636cd83666cc6e01b33636c6c3b31b666835b363661b36cd81d3ac0d9cc79c3cc1db61b0e70ecdb0769c01bad1b6cc1b1d8eb438365a6b6359b0e70db33661adb306e01ce8ce4d9b1b31e386cd8d98f1e06cd9b1b360d66cd8d9b01b366c6cd83666cd8d9b03ad8d86d9b1b300eb1b666873a1ce8c79a6c373360da6c7366c1b336639c0d99b1ce1b3636639c1ad9b1b360d66cd8d9b003cec339c47ad1b666cc1b1d3ac300
  decide +kernel

theorem part_lrrrllllllrllrrrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb9d866e26ccd98e74366c6cc73a0dad3686d99b303666cd86ccd8d9b1b36074db336601d636ccd8363a7618eb4db0769b06cdb360e5a6c1b363663b1d8366c6cd8763b036cd8d686cd9b1b300771723ceb0ce7181ad96cd8746c3656ccd9b1b360d99a6cd8d9b036b4d86d99b3036cc6b66c6cc1d3b300e771680
  decide +kernel

theorem part_lrrrllllllrllrrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrllllllrllrrrrll part_lrrrllllllrllrrrrlr

theorem part_lrrrllllllrllrrrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce8dc3718e67386cdb46b603674ec1ce8dc1cd39c3673035b6635b0e743a761b06ccce71d98db41b635b0e740356d8db0e9d839d1b81b334d9b635b06d8db0e9d8076663d3b0d8d980dd8db0dc37461b36366b0e6ce61ce359ac072b99d636c1d8db0dc0d9b1b361cdcc39ae601e6363ad879c0ec71b336cd83666c0ec71b6638738e9c1d38ec70db361d380d9cc766c3b076363b876076636c370e71ce0e9d61b1ce39c01cd8e70e71ce0e9d86e1b39c1cce98dc7380d9cc7361cd8e707636c39d0d9ce0e9d86c6ce700d9b1b3361b69b0db33606d98d6b4d83a760738e9c3b36361b71b03b361ce1d99b60ecd8074e35b66c1b3360d9b1ccd87670db33603a71d8e1b8e706e3a70ecd8d86d9b000
  decide +kernel

theorem part_lrrrllllllrllrrrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab6c6b61d98f3074ec3703719a6cdb61ad836c6d874ec03b8cc7a761b1b303b8cd1ba761b86e306e839b1d8e8738ec707636c37439c73839c76386e3a701b398ec6c39b1d8e0db1ad873a1ce39c1d3b0dc39c73806ccd8d66c6c36cd8d86b66c6cc0db3361ad9b1b307663b303a78763c1e71b386c36d8db0d81b99a39b8d83b33986e69b6803cc761b336cd83666c1acd8d9a6c36b6361ad9b1b301d3c3ac70db361ce0e7874e1e71b1b839ba3600738dcc6b6c0d69b439c786e0e71ce1ce36cd86b6c074e3b18dc74e0dc74c78dc03a7661b86c6d98ecce60e5686d66c35b36360e9d83a7586e0ee361cd9b0766c6ce60ecdc07663b360d99b361b33639b36000
  decide +kernel

theorem part_lrrrllllllrllrrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllllllrllrrrrrl part_lrrrllllllrllrrrrrr

theorem part_lrrrllllllrllrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllllllrllrrrrl part_lrrrllllllrllrrrrr

theorem part_lrrrllllllrllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrllllllrllrrrl part_lrrrllllllrllrrrr

theorem part_lrrrllllllrllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllllllrllrrl part_lrrrllllllrllrrr

theorem part_lrrrllllllrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrllllllrllrl part_lrrrllllllrllrr

theorem part_lrrrllllllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllllrlll part_lrrrllllllrllr

theorem part_lrrrllllllrlrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x736363cc734735b0e6c0e7866ce339c6876366c36c63a7039b1b1b98e68d8738cd9ccd0f1e19acd9b1ce00d96c9b34d9b06ccd98d9a6cd80ed8e1ce706cd66b0d9acd981b36366c39b360d9b1b361b3a0d9b33661ad3666cc075a359b361b0dad86cd83b3873983acd91b36366c3686d99b30d9b1b361b0735b346d83a6d8e01cda70f1ce0d9b661b360e6cd9a36c1d8db1b41ad3666cc35b1b336603b1b619cad366c6cd81d9a35a9b435b35872c39b63687369c01ce2e71366d986cd8731ad3666cd0d6c6ccd9839c0e667389b3636c6c6d361ce00
  decide +kernel

theorem part_lrrrllllllrlrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cb4dad1cd86c7366c366cd60d839c67389b36366d61b4d86e0370db66c3366cd870ecd866d69ad0c19b93369ad35a1c6b6366cd8386cd9b1b360e366c6cd8d9b07030
  decide +kernel

theorem part_lrrrllllllrlrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrllllllrlrlll part_lrrrllllllrlrllr

theorem part_lrrrllllllrlrlrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cce718d9b1b360d99ce31b36366c0eb46d9ac0dc66c9b3c78399cec0738ce718d9b1b3b1b601d68ecb640eb46cd8d9b0d69b360766a35a6cd86cd9b01b36366c36cd83669b361b81d4d9b1b1b360eccdc61b36366c366c6cd80d9b1ad8c6cd86cd8d9ce0d9b1b3600d99b346cd8d9b06cd3668db3606d9ac366cd606ccec7618d9b1b360d9b1b361b36366c0db33661b666cc075a3669b361b366c0ecd86cd9b0d83b638739c0eccd91b36366c366c6cd81d99b30d9b1b361b34d9b01b36366c366cd8366c6cd86cda00db3666cc366ccd9839c35b361b3669b3606e072cd9acd986cd66cc1ce1ad3666cd835a6ccd9a0e700
  decide +kernel

theorem part_lrrrllllllrlrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b358d8d66cc6c36c6d83666cc6cd8d9b06ccd98db3606da36d80e6d8d87639c1d3876366cd86d683b1b58db03ce1e40e9c6d8db06ccd98d8d99b31b0dad86d6c07369c3c73839c3b1b3668d87636c6c1e63680d69b636c3639b3587366b06c1b2d936c6d86c6db0db0d80
  decide +kernel

theorem part_lrrrllllllrlrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllllllrlrlrll part_lrrrllllllrlrlrlr

theorem part_lrrrllllllrlrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e5e31cbb10cdb6336c63b466d68c18e75171e7174ec30ea766430
  decide +kernel

theorem part_lrrrllllllrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllllrlrlrl part_lrrrllllllrlrlrr

theorem part_lrrrllllllrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllllllrlrll part_lrrrllllllrlrlr
