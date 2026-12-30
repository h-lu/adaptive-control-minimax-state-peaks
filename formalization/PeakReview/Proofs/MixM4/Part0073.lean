module

public import PeakReview.Proofs.MixM4.Part0072

/-! Mixed root 4, leaves 1433998 through 1453657 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrrlrrr : start.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b2b2d771b86e1b8e0e6c6e1bb074c6cd9a8da371c9b03b8dc366c39d1b07a38f1c368da6a6d8d98735366a1cd8e6b0e6c73600f33366686ec333998e671b273639c39b386c03569d9b0ec3936761cec1d8e07b8e34036ec3d837474359b0e96b6366c3b361ad3668366b1d8d9b039d86cd8d8eb41cdb0e7600d99a6ca67671b3835b36366c0e66e1b4766c6cd80d6cd8d9b0da6c6cd81d9b1b346b36366c0366766c1ad9b1b41acceb435d9b003ce3635a3a6c6b6878db0763ad83b1d806b4bd8d63ac6d9b039c73839d86bad81b8dd800d6b8ece0dc6e0dc87a67663a1c1af1e1e3c1ccc371a9cc680f4d5ce370e4e71b87a380deb03a935dd8786ec386e8dc3a607ccd1d3341d4d93a03598
  decide +kernel

theorem part_lrlrrlrr : start.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r (by decide +kernel) part_lrlrrlrrl part_lrlrrlrrr

theorem part_lrlrrlr : start.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r (by decide +kernel) part_lrlrrlrl part_lrlrrlrr

theorem part_lrlrrl : start.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l (by decide +kernel) part_lrlrrll part_lrlrrlr

theorem part_lrlrrrl : start.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x79c5eb91cbd8423696e3a5c86c6d69ad135a6b3651ad3674c23835cb709f25c8762b9c4d7c6069ad3b36175a366cd81762d969b360bb45acd9b043d2ec90db2a74ecd83d834de618d69b361acd9a1d68e1b26ceb47583039c73ca161ad2d5b314f4a8d556d32d4dd19a239c754e8560
  decide +kernel

theorem part_lrlrrrrll : start.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ba8de3b0bf89e7384139c5e3dce13083768af958f29c14e715f298f530a0
  decide +kernel

theorem part_lrlrrrrlrlll : start.l.r.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad33369b471b35a30d8d5d29ad26b535b23686d4d396d26d1ac18d69726e93748d8dad31b5a61ce072d986d98adb3614e5728d5b49cb335b3846d4d6c83a56d8a6b46ccd98ce93666cc71ad9c235c9ada40da0
  decide +kernel

theorem part_lrlrrrrlrllrll : start.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad572c9ad438b4e5972c9d86b92ce58d99b31c672c355ace581b98731b4c36d37065ad6d1ce0e26b50d5a6ace51acd686b4cd4d99b386d1b4b0d69b3506e61ad87533572b46ad68331ab9366c58d9cd8d872e626ce3670b90d66cb1ace6725836c6c6d8d87339872d3668da1b36370d9b1ce0d69c9b4d835b1b26b636c1ccd9c06cd98cd58d99b31a6ae40da71b5368366b0e5972c9aae591ad2ce5399b385b1ca395a6b4b3941b1a1b3639c369ad1b8335b5361396369b61b361ad3566c366c1ae61b62754cd69ab46b5838e40db0
  decide +kernel

theorem part_lrlrrrrlrllrlr : start.l.r.l.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4d8e70d9b1b0d72359ac366d1ad1ad35a366c1ae46cd68366c7386cd8d86ccd91b36366c1b4dac35b0d9b1e366cc6d06d3683671b360d66cb40d956ce70d9b0c74da46acd9ce1b4da361b43a6b4c0d9b873873361b3364d6c86b639ae630d9b0e72d31da365a6b981b4db03671b4e0d66cb41e38d8d98dc6c7368e1ab660e6b27359c1b4da1d6cc359a8eccd91ad66cc0e69ce06cd68d8e5a6e4b5c91b68366cd806ba371b1b269b35835ae46cd8dc3663968d9b300da6c6b568dc0
  decide +kernel

theorem part_lrlrrrrlrllrl : start.l.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrlrrrrlrllrll part_lrlrrrrlrllrlr

theorem part_lrlrrrrlrllrr : start.l.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b363670cda4d9b1b3619c8db1b1b8d871acd61b63636b46c38e90d5738e626e472ad9b1b36137483667266b61b63636c6c3391cd8dc39c6c39726b90da6b46d86d39b239b41ad1b3581b3999723746cd8e4cd90399ce0db38566da6d0ad1d2b6cd8535a1b3636a6c2d3731635a6b46d86b4d68dad06726da9b42c39c6cc5b26c6cdc366c337384d6070
  decide +kernel

theorem part_lrlrrrrlrllr : start.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrlrrrrlrllrl part_lrlrrrrlrllrr

theorem part_lrlrrrrlrll : start.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrlrrrrlrlll part_lrlrrrrlrllr

theorem part_lrlrrrrlrlr : start.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x72ba64f8a3671c9749b36366336ce11aae4d5748395d29d46cd98b9366cc71b6708e969d2e9038e7136996d3639878cbc646cd8d9336cd86366c6c9ac73366c368356d989acdb3181b4ada672356a3666cd86d1b66c346b3668da399b361d06d2db313a5b66301b39d07cc98f94c30d6f18d86b71b09ce26cd8e70f1e1b1a3671d3a3618e720
  decide +kernel

theorem part_lrlrrrrlrl : start.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrlrrrrlrll part_lrlrrrrlrlr

theorem part_lrlrrrrlrrll : start.l.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7d7321eac17a388db4f1789e47b1c730dd3a0f63b0ec61b6a6d9b00eb1e7400f968ea2e64ee47c91e986e71ce1ccd86cdb8d80f334d98de68f3403cb4db9c6c076dce36000
  decide +kernel

theorem part_lrlrrrrlrrlrl : start.l.r.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x779c6c6cd0759a1e563a1ad2b43b5cbad984e5c82f8bc4e3b335871d63c1cb9e01e0eeb47605e5cb70e7023d68d63ab1b673039c73839d686f33981bb0dd601b3ce499ad35a2d6733987390d65acd9807a6d9c6ce06bb36366c06e3799a07b34366c68dd1d03ce4bc4f17235b36366c1ce1da6c6cd83c1b6730e723b36366c1ce600771b878f06e38e60d69cb9727380ee3c398e71b06cf271cd8ece61e0e5ce000
  decide +kernel

theorem part_lrlrrrrlrrlrr : start.l.r.l.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ea9e78761b8d8f1b01d3b8dc398d9b87301d763c3b1d03bcccd9a01bb38e63660ecd350eccc7503746d4d9b5a6b40b66e5c9d604d73d309d9b5a6c08d66738e6c3c6e0e6c7361b8dc06e5c9cb436ab59366ac06b9b1d8d61b8e707363a760e71b80dab586d65b349b2d901af3879c1b8dc3c0d9b6636b4e40f8dc3ce0d9b1b381b672366d69ad000
  decide +kernel

theorem part_lrlrrrrlrrlr : start.l.r.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrlrrrrlrrlrl part_lrlrrrrlrrlrr

theorem part_lrlrrrrlrrl : start.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrlrrrrlrrll part_lrlrrrrlrrlr

theorem part_lrlrrrrlrrr : start.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f8bd11f21ecd36687c87568ee6700f3c39e00f383da2e9e0ec3a76cec06f38d9a07790f807ee2603de3c23c39792780
  decide +kernel

theorem part_lrlrrrrlrr : start.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrlrrrrlrrl part_lrlrrrrlrrr

theorem part_lrlrrrrlr : start.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r (by decide +kernel) part_lrlrrrrlrl part_lrlrrrrlrr

theorem part_lrlrrrrl : start.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l (by decide +kernel) part_lrlrrrrll part_lrlrrrrlr

theorem part_lrlrrrrr : start.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7bb6c17882f5dd8ec0be38ec741e703b91762079c0f7223e71c68dacda66cc0f339346bad358d9b1b3803b1dad1b67300e9dc71c9b38d81e506cbc98dce16cf31e9826b9c73846f0e34e9c68db1c6c9b63b0e71b80f29bb1721ce8db1b5a035d99c86ce9d007d853b40dcacd515ad95b34b91ab5435cadcc58d6a0b9c46d6368a72d2d9358d9c6cc5b49ce3670b4365b626cd0d5ac5b4d686b4d9b0b5a1b35683355cac6cac6cd6c2d365365a684d5ca5aab483d69a1ce2e6c47a8e56a0
  decide +kernel

theorem part_lrlrrrr : start.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r (by decide +kernel) part_lrlrrrrl part_lrlrrrrr

theorem part_lrlrrr : start.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r (by decide +kernel) part_lrlrrrl part_lrlrrrr

theorem part_lrlrr : start.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r (by decide +kernel) part_lrlrrl part_lrlrrr

theorem part_lrlr : start.l.r.l.r.ok :=
  Work.join start.l.r.l.r (by decide +kernel) part_lrlrl part_lrlrr

theorem part_lrl : start.l.r.l.ok :=
  Work.join start.l.r.l (by decide +kernel) part_lrll part_lrlr

theorem part_lrrllll : start.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4b54cd694b5696b24ad95a994
  decide +kernel

theorem part_lrrlllrllll : start.l.r.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b363635a9ad1b0b366c66b4d863568e69569ad2b24b599acb646b4b6586c6b2ad9524
  decide +kernel

theorem part_lrrlllrlllrlll : start.l.r.r.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrlllrlllrllrll : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab662cd6cc9635b36366c166d9a68b0d7499b30d6725b3b189b636364b66c6cd846ce9d06cd2d69360cda99acb61d8b1ad3a741acb64b666cd84d8e5d6268ea59a84
  decide +kernel

theorem part_lrrlllrlllrllrlrl : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3666cc2e35b336616366b46cd68356cb466ad996c8c6d358d9ac0d9b1b1b3619b63668db1ad831b4e1b58cdab5146cd36366c33636a50b5b336459b65a8a762d1d998b3ab14d86d36369b60b66c6cd84e63b45e24d99b31b636c16cd98d9b09e31d68bac484
  decide +kernel

theorem part_lrrlllrlllrllrlrrl : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36c366c2d9b1b3613c98d99b1b636c16ccd8db1b609d30d99b1b3616cd8d9b09b1adb1b30b5b6361360d6cd86d9b06e5a6b0dad35a05b66c36d0dacd8759b0273639b0ec6c76360b66c74cec611cb5a8ec366c6d46cda06da3636b4d686d9b02dc71d9ac3ad8136c6d876358e9ac16cd8e99cc23ab1d1ccd5a3b00c
  decide +kernel

theorem part_lrrlllrlllrllrlrrr : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0db1ac6cd82db1b361b38d613b361e60e669a9b363674c19b3358d6c6cd82766c3b036699b3616cd36366d827931ab66c2d5b636684f260d5a6b63b06b4db1d81aae3561ad6c4d68e9d05acbb1d1b63b0355b3a60d762e4d686ba5d272d026d8d8d670da69cd0b69b1b4d876358ec6b046cd8d97239c6ab5a435a6c6b646cd8d6c81ab366c3636b4760b66c6c738d84d6a6b62e580c
  decide +kernel

theorem part_lrrlllrlllrllrlrr : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrlllrlllrllrlrrl part_lrrlllrlllrllrlrrr

theorem part_lrrlllrlllrllrlr : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrlllrlllrllrlrl part_lrrlllrlllrllrlrr

theorem part_lrrlllrlllrllrl : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrlllrlllrllrll part_lrrlllrlllrllrlr

theorem part_lrrlllrlllrllrr : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b336366c3b31d83b1d86c35b36366166b66c6b0b1ad996a335acb446d968b6cb44ea5c8335a763b0763361b669b0b5b4d84d3b315d628e97499ad063b1d866cc7568ba935a6c6cd835a763b0174e8cd93a974a6b631ad3b1d808e99b1b31ba2d68d616cd8d98d696b46ad826cb4d9635a6c5b23665ab1b362da40
  decide +kernel

theorem part_lrrlllrlllrllr : start.l.r.r.l.l.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrlllrlllrllrl part_lrrlllrlllrllrr

theorem part_lrrlllrlllrll : start.l.r.r.l.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrlllrlllrlll part_lrrlllrlllrllr

theorem part_lrrlllrlllrlr : start.l.r.r.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccd366c6b0d6c9ad9b03a6365b259acb65313536c6b1b3561adb0d6c1b636c3c9d06ccd9b1b0b8d99b36366c163566cd8b6466b36696cc8c365b32c66b54c18d9a6cd86b4ec16b46ad533668a6cd8d3b1d82d9d3a1356ccb466b665a8c6cd6366c16b52d99b083599ad25ab648dc6e1b3706b4d8dc6b0d58672b67074cecc6366366c6c3356cd8e06cab35586ab5a355c2ad94d66959a899accd99a338db30d59aa365666c492
  decide +kernel

theorem part_lrrlllrlllrl : start.l.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrlllrlllrll part_lrrlllrlllrlr

theorem part_lrrlllrlllrrll : start.l.r.r.l.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrlllrlllrrlrll : start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad6c8b66731356b66689adac2365ad1b2d90f2976646d94bb311d4e42da719ab4d5a8d84d99b1b16cd8cd9b09b34e8b66c6c6cd846b4b65b13a5d988763392dccd84e6725b3c708e5aa1b38cd69ad1b418
  decide +kernel

theorem part_lrrlllrlllrrlrlrl : start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad68d70dad35a1b66c0b6c6c6d9ac3b3604dad1b61d636c5a3a6b416cd8ec74738236ac761b38e568dac0d9b1ccd85ad3b1c26d8d8da6c2d9b61b3611d38da760374b4da5c86d687565b3348eb416d69ad0dacd683ad355a1d69ad026f25d23792e90e9d0ecccd27671c72474e82dad39686d69ad06d65a6cd8b5436b4d65a046acd96a3674b9435b15d274d6c2d9472b4d9d8c5ad8a06d66b0ec3ad1c2db3587875a384d69ab9580cdc6c766c3ad05ad6b4d826cd36b46d82d6763846cec70b761366c6cc5b63621d5ac3ad83b51da82db3639c13acd68766b0756b0ead605da3b43b1d823ad875b0768ed05b66c738275b0ec3ab51d6a0bb1c763c106b6368f3169d6c6b60bd38472d3b4b9174818
  decide +kernel

theorem part_lrrlllrlllrrlrlrr : start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab66c6cd874d6c0b5ad8d9b0e6d8136cd86da1d69ad0ecd605b5b0ec3b361d9b0235b4cd985b666cd8d9b026e33b18b99d9b0ec10ee31766276b43ad0e70bd475a873c11b6a662ead61e1cc43676386cd86b4e5ce16e74235728336d8d68dc16b9b1b11b5a6c6d3682db339c11b666cd82d7339c236b69b05b5cc21e4ba8dcd8d85d988f38e176646d9b1b0bb3105ad8da359d8b46ad4e56a08
  decide +kernel

theorem part_lrrlllrlllrrlrlr : start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrlllrlllrrlrlrl part_lrrlllrlllrrlrlrr

theorem part_lrrlllrlllrrlrl : start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lrrlllrlllrrlrll part_lrrlllrlllrrlrlr

theorem part_lrrlllrlllrrlrr : start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccd9b0b66c6cd84d8d6d3616b66c268db316d9a269d2ea4c3669d8e16cec709b36366c2d9b1b3611ccec741b6362d9b1366c6d8db05b36366c23674c0cd9b1b16cd8b1ad9b0b666cd846b66c2db14e976486ccecc2d5e62366745ae235c5ab91b36362db1b105d60ecc576629d4ba91cb935b1a1b6366366c2db1b1b361398d99b6366c16ccdb1b609cc35b63616b66c26c76662ecd136067662ecc4cea5d28d725ad0d9b1b3616cd8d9b09a6ccdb1b60b666cd84d1b2d9b0b666cd84d3b31766260c397499b26cb61b2d98b666c4db25b6688d6c3a5a619ab535a36738366c5ab1adb0b5b11d8b53a5d20b86b4e9d0d9b0e9766269cea31ad0cd69b1b361d92ecc4ce5d24d696c860
  decide +kernel

theorem part_lrrlllrlllrrlr : start.l.r.r.l.l.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrlllrlllrrlrl part_lrrlllrlllrrlrr

theorem part_lrrlllrlllrrl : start.l.r.r.l.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.r.l (by decide +kernel) part_lrrlllrlllrrll part_lrrlllrlllrrlr

theorem part_lrrlllrlllrrr : start.l.r.r.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb64b666d8d84d8d95b299ad9b1b0b0e966c356a6c6c966cd8d92c4d4d99b636616ccd9b609b1ad9a6c2d6d8d84d8764b6cc4d36a66d621ad35a3a6c6c2d9a6da3704d6c6d8735a3685b36c399b08e9c72d63b0366c6c7316cd8cdb1b09ba068d6a66b665a31b334d9b1b2c1ad3686ccd92e365b25c26a6b5968cd6b2d18db1ac6cd5839726b635b0366c6c6b63616cd8d6359ad82764e86b33674c6c2d666cd8d9b04ec9d06cb6c6c2cd6cd2583660da5a6c6ab5266b4e8d8d5a4c36666d36366c35b1b066b4dc374e8366cd836b4d68760c6d4b951d4bad152735a3635a919ab3558d5b0d66c35ad35a1b60cd66c6b351ad86d8d5a5c3986395d2c6ce38d6a5b036559b2ac36b455b4d68a9ab6951312
  decide +kernel

theorem part_lrrlllrlllrr : start.l.r.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrlllrlllrrl part_lrrlllrlllrrr

theorem part_lrrlllrlllr : start.l.r.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrlllrlllrl part_lrrlllrlllrr

theorem part_lrrlllrlll : start.l.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lrrlllrllll part_lrrlllrlllr

theorem part_lrrlllrllrl : start.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ada370d8d96b44b5d274e86d361ad92b56ccd14d9ab1b3560d65ad04d995b29b32d4db29ad9686c5b20
  decide +kernel

theorem part_lrrlllrllrrl : start.l.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b358da36c65b89acd682d69b1acb5935a0d96c9ad61b8b59365b216ccd5b26c2366b58c5b3366c1b3359ac6c2d99b36035b5872db3074ceb1c1b662cdb135b6315ad623a5a6d8b41b361b3a6363666cd86b66874b5b341b663a36cc740d9b06b6c3968ec66b835b4c674c6b662ba61cb66cc3a560ccd9d31b1cb6cc3968db31c6ba06cd81b2d935ac35a716b689b3623356a6c6cae994d94366c6b61ada356366c166ccd9b1b360c0b6669b36366c1ad6686cd366c35b306b663a35b31d06ad3568d9b0d76616bb309ba2dd10d66c6b47662ceb163a59ac0d56a6b46ba2d64d96c86cd8d63a56a6b3580d9b1cc6ad35a36c1b3359ac6b06cd8d6a6c359b34d804
  decide +kernel

theorem part_lrrlllrllrrr : start.l.r.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b2d64d4dc5b25b2366c6c6cad4d83596b26b46d8cad6c714d65ad21b34d98d65ac9b340d69b35961ae4d6c0d69a74e86c74ad266b4ec6d83a66c3b25b66267536b0c6d2d0c73a363635a4cec761b1b31d4ba935a35a11b2b3654d59b282d9b1c6b4d86ad991b3634d9b1b360d66b4d06ec8d1d32d9358d6b45365b26cb51ad35b1ad82d643659a6b4b49b2cd636c65d3a26b40d96b49ab504
  decide +kernel

theorem part_lrrlllrllrr : start.l.r.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrlllrllrrl part_lrrlllrllrrr

theorem part_lrrlllrllr : start.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrlllrllrl part_lrrlllrllrr

theorem part_lrrlllrll : start.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrlllrlll part_lrrlllrllr

theorem part_lrrlllrlrl : start.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ac
  decide +kernel

theorem part_lrrlllrlrrll : start.l.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1dd33b18d8de1c6cc34e71ce1b46f47835e3c0f1ac78d81ad2dc71b380ec99e673863a81d619aeb4c676c31ad1d39c766c0ecd83a7b341d99b036b47661adb306ceb0d96c07b38676c31cba41d8e36c743a5d30e9eb07661d98f60ecc1ae8ed835d1d6c0376336c63b3176301d6c751b2d8ed81d30ed235b33b0e760ec71d8e81d72603a1d4f3a2c28
  decide +kernel

theorem part_lrrlllrlrrlrll : start.l.r.r.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x767132f638d371b076a1c8d7499b361ac6b3a2b9c474e8cb66c3666c359b31d8e1ce86cd1b36366c39c06cce70d8e996c4e673873361d8e39d0d3a64e71ce1b01ad8d8d95b23665ac836ccb59b139c6c6c9cba4cd9cc36703ce2759ac74e1cc0ec9d40
  decide +kernel

theorem part_lrrlllrlrrlrlrllll : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccec3666c3a7473a0ecd1d1e6cd83b21b1ad8d6b0db1ad81d2d3a740ec99d8c66d5b2369d0eca7661b3a0d6c66d30366b1b3586ce8d9c1e6b60e8dcc76983635b1ad8763b03acc676386763b0e9d807633b1c35a3b25d61d9c1da4ba8ecc1b358d9b300
  decide +kernel

theorem part_lrrlllrlrrlrlrlllrl : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d698cbb61c4ed1db0763b03a5c758764b8ec0d6c6c7b0ec1d9b1b3606d68dd8ec0d768d9b01e6cd83b235d8c75a60738b93658d969b2d0e66c6b51b36398e666a86b363999ab50365b266cb4c6b56359ab0db1ad803671ad86ccd61acec359d81d9b1b360ec8d75a366c1d69835ad9b1b3606ecd8d9c06ecd8d9c0dd9b1b00ecd8da1676b42e91b5b360d6b66c0ed876cc00
  decide +kernel

theorem part_lrrlllrlrrlrlrlllrr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d698bb38d0ece83ad8e17666876740dab46cc753a3660da67b0ed0766c6ce606cd8d8f9c1d836cd8d9b01d2e935c8d698e5c9d1ad3439c731ab546cd8d9b0d9b1c6ccb07334d6a366c6c73335406bb1b360eb630d9758e1d9b1b40d68d9b1b1ccad51b36398d9c59b28733355a8d9c69b2b500d667476cd81b3a36c1d8ec8db1d981d9cc73360dab66c6cd80ed276663ce39c371b00db398d9b06d6cd8d9b01da63b31e71b86cd803b363616b66c6cd81e6766c6c0766c6d0b6cd8d9b039b3b33400
  decide +kernel

theorem part_lrrlllrlrrlrlrlllr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrlllrlrrlrlrlllrl part_lrrlllrlrrlrlrlllrr

theorem part_lrrlllrlrrlrlrlll : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrlllrlrrlrlrllll part_lrrlllrlrrlrlrlllr

theorem part_lrrlllrlrrlrlrllr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ec746d8e874ba60e8eb3b0d6760ec67381d690e975a48
  decide +kernel

theorem part_lrrlllrlrrlrlrll : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrlllrlrrlrlrlll part_lrrlllrlrrlrlrllr

theorem part_lrrlllrlrrlrlrlrll : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x763a36c7660d8e97631b0d99ad873366706d33b0738d6a0e761ba1b361ada635b4c3666b63503a59d8b1d3b0e9d06cd6399b06cb98ecc3699b5879ad80ec7435a6b0d9a9b3951b35366aa1b635b00dc96ce5c367660d676c1b336c072b59356a8d97272d0e71ad3681cec370d9b0d5cb1ab51ae98d7301ed8746d8ec874bb243b16762d1d3a39c1ab58d9b06ce2d9b13996cd88d9b16cd89b2d9b10d69b3546b35a1d8ec3b1d800
  decide +kernel
