module

public import PeakReview.Proofs.MixM4.Part0022

/-! Mixed root 4, leaves 450243 through 470019 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllrlrrrlllrlrrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4e5728d996d26d38b66c4366da8359ab51ad369721b4dab5036636a6cad9c5b21cdad06d5355ab50e6d606ce0d9c5b389ab9472d3a5a1ad8b66c4db23969cb41ad4d68d5a6ce2d4357326b46cb4da5c81a732b5a366c5b26ae6435a6ad35a0d56ad1acd686ad4d5a6ad0390d9b16b36274b66c472d37486ad395b32359726b5906b4d68d9ad0d69ab51ad35a06cd8d86ccd8b99b1366c5ccd88d96ad8d8c74b6435a6cae46cb5a4d996c83569ab51ad35a1acd5a8d5a6ad40d69b41cb5b138d9b0db1c6b0d65b389ad472d39686b693a366c0da635b173272db11ad361b32d935728d6c5b272d906cd8d9b0d5a6ad1acd81b6380
  decide +kernel

theorem part_llrllrlrrrlllrlrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_llrllrlrrrlllrlrrl part_llrllrlrrrlllrlrrr

theorem part_llrllrlrrrlllrlr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_llrllrlrrrlllrlrl part_llrllrlrrrlllrlrr

theorem part_llrllrlrrrlllrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrllrlrrrlllrll part_llrllrlrrrlllrlr

theorem part_llrllrlrrrlllrrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_llrllrlrrrlllrrrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b35c8b6c4d96c6d2d916cd688da5b49ad2da43596c9b58da3968ce6c72e461ad8b969b5860
  decide +kernel

theorem part_llrllrlrrrlllrrrrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8e70d2db1c736384e9d1ad8b56c86d5a35a6b906e3d05b635cad4369ad1ab4d6c5b20e71b36ad030e9974cc74d68ce9b586c19cb9365b2363744d9726cb6472e4d66b41b4d6c8dad030
  decide +kernel

theorem part_llrllrlrrrlllrrrrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ae5365b388d672d0e5ac9cb691acd69b0366d686d5a8dab40d98e569b8cb6711b32d64d6c5b3621b39ab941ad5a8d69ad0dad1b5681b63835b16c73370b61d34da586b3a58d6c1cad9395a8d71c66ce2e4365c6b62e46ada5c069b3370b66c4da5b3623666b6360e96b626e473398395ca6ad46cb4db1721b32d9b1356b23969d2e40d983726c6cd86cd874da8db0d986a72e64dd23726c35726b2d9c46b4dc835a6b46cd86cd5a8d9b0366c6c1b4d8d98da6c6d1b0d3726c6cd86b4d872d6c4dc8d9cc37271b3606b4c0
  decide +kernel

theorem part_llrllrlrrrlllrrrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrllrlrrrlllrrrrl part_llrllrlrrrlllrrrrr

theorem part_llrllrlrrrlllrrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_llrllrlrrrlllrrrl part_llrllrlrrrlllrrrr

theorem part_llrllrlrrrlllrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrllrlrrrlllrrl part_llrllrlrrrlllrrr

theorem part_llrllrlrrrlllr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrllrlrrrlllrl part_llrllrlrrrlllrr

theorem part_llrllrlrrrlll : start.l.l.r.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrllrlrrrllll part_llrllrlrrrlllr

theorem part_llrllrlrrrllrll : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cda8d69b1ab968371b36a0bc71e384e59ad1ab4d5a1acd68e59cb416b8d9b0d9ae08d5a6b46b35a1b32e64d68d66b06b34d5ab435a6b1ad396819ab356b0d9ac36a6b46cda831ab536c5a36c5a9ae4365c6cb46cb58d5a0cd9b1accd86cd8d9ad410d9b86d85cb926d4d66b439b42d9b1b611b36a3666ad68371b36a0b9b1b87363704d66b472e39686b35a359ad05ad8d9b0d9ad820d66e62d1cb4ec5a1ab39b46d168db85a6d38e96b560bc40c
  decide +kernel

theorem part_llrllrlrrrllrlrl : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrllrlrrrllrlrrl : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd6366e4ba0d9b582dc6cda86cd84f25c9cdc370b72472dc70b5b31371b61e36d05cb99b821ad395a3972738d8b72416ce968d729b46d70b6435ad1b39682371b85b89ad5a8d672d0d6ad46acdc56a0ce9b474dab0435a9b472d9c2d5b321cae64e56c8d9c6b9c19b32d6e106ce5d0e9c6dc62d72819b58d72b43569ad1ab4d9b16c836746cdcad031b38e71cd82d99b3704d66b1b636c16ccd6cc2369b1b6616ccdb09acd9a2d99d10db8e16e49e3b439e0b6d8d846b69b1b0b7363613b1c76385b666c20b5ad89ad46db0b646ae935c8d716c86d4e8dc97235b326b46d98b641874da3a6d582d9b84d672d1acd686ad4d73a15ca395a9e4ad419b4d8d6ac6ad5820
  decide +kernel

theorem part_llrllrlrrrllrlrrrl : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8e6c2d6c366c73616c365ab5871b3366c2e0d6cc5c6cb66c2c74b36b160dc716c9b32d91cd8d8ec336c6c5d886cd8dc2e9366c6c5c8d6c719b34da2e40d366c6c5b3626cd8b6711ad35a1b3366c2d9b13a5ad88d9b4c1cae53568d69b62e436716ce26ccb9472d3a5a0723b31a6b6c31d2ea472e5369ad81b335b0e8cd69b1c63666ad9a19acd35a30d96b619b4cc7662db4419ad62cd6c58e99d88e5729b43671726ad1accb646cd8b3665a35b16a0c359b4b946d872b935ac5b4a3672d40
  decide +kernel

theorem part_llrllrlrrrllrlrrrr : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72b4e568dc71c66ce2e436c6c5c9b8e2d1b36370e8cd9b1b61720e66d2d686ad35a3666e19cad9034d69cad1ab65a1b32e53665ca35a74b41b36a366b46ad9c5a06366c6d87469b63638c6ccd8d5b360cd99b1ad186b34d5b3434d99b1ad18db33619ad99b0c1b3366c2e5b84e66cc6e39c19b38d6c2366c6e1b619b4d8ec31ab66c3666cc335b1b1d1066cd8b4e568d9c65b235a6c59b38b46b6c3350d5a9ad1ae2d91b32e935a366716c830d9b85c9b4d8d6ad1ab582dce10
  decide +kernel

theorem part_llrllrlrrrllrlrrr : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_llrllrlrrrllrlrrrl part_llrllrlrrrllrlrrrr

theorem part_llrllrlrrrllrlrr : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_llrllrlrrrllrlrrl part_llrllrlrrrllrlrrr

theorem part_llrllrlrrrllrlr : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrllrlrrrllrlrl part_llrllrlrrrllrlrr

theorem part_llrllrlrrrllrl : start.l.l.r.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrllrlrrrllrll part_llrllrlrrrllrlr

theorem part_llrllrlrrrllrr : start.l.l.r.l.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce366c366c2dc71b8e13672e1b4d8d65ab41b58d9ac19b38db1b568366ce0c371b5a1cd5ca35ad0738d9b50726ce6ae50db0da6d68738391cad395a371c719b38b643671726e38b46b638cd99b85b40e66d2d686b4d68e5b172b640d356a72b946b371686ce2d9c4d9c5b4e235a74b906cdac366b51acd9c5a81a0d95aa7368dc2db1b11b638b66724dac6ce9741cd85b8d9b50e6e0835a6cd8b64738ad4e6c736856d8a1acd9c5a3569ce8d722d9d103397256ce743b0b647370dc39b586e0ce5c98db46b95a1cae535a3569ad8b41b36366b95a066d5a8f0dab51e8306e54e6696c9b39c36c2e71c906ad968d5a9b70ad436a6ae55a818
  decide +kernel

theorem part_llrllrlrrrllr : start.l.l.r.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrllrlrrrllrl part_llrllrlrrrllrr

theorem part_llrllrlrrrll : start.l.l.r.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrllrlrrrlll part_llrllrlrrrllr

theorem part_llrllrlrrrlrll : start.l.l.r.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad36398d69ad1ad382d69ad1acd86b4d8b5a6b413669b4cd85b33635a69b308d9a733616ccd8d9b1cc26d4b59b344369b1cc6b9368da6c1b31ad36366c35d26c6c6ccd8369c1ccb66c730b669b1b4d8d9b061b3986d336366c5cc35a6b46ce1b332d9b10d5b31b34d996c0da0da4d999b4d8d986d386cd8d98d999b2369c1b34d96c366c6ccb641b33635a66cc3599b31b2b59b0366b1ad366c06b4d8d9c3749b1b1b3360d6c6c366c6cc74b5368dc9b06ccd9b06d3836669b3636619b34d635a6c6cd830d99a6d36366c1b4c6cccd98da66c6ccc369c1ab66c33669b336181ad35a356b1ab581ad8da0
  decide +kernel

theorem part_llrllrlrrrlrlrll : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cb64d6c8
  decide +kernel

theorem part_llrllrlrrrlrlrlrl : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ace5a35a72d0d969b62d1b2d36c5a0
  decide +kernel

theorem part_llrllrlrrrlrlrlrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b358cd5b46c63a96cb623a99ab5631ba90d9b172d26cd36c2d9b11b4d8b66c6c4ea5ad8835a6b46b4d686ad4d5a8d69ad0366c6b60d95ce29b8d398ec9706cae54da71b16c9b6362e41ab5359ac355aa6b4d681ad4da0d76271b361cb6935a1ad62d9b136d23666cc396d89c6cd81ad8d8768ad8d9b0d9c56b8b46ad8b64de20d6c6b61ad8d9b035b1b40da6b35a1d86d8c764ba663752366b58781ccd8d8d69ac6cd81b3359b43673074d3b0dd30d6b1b4d86da0ea719e36391d92e61d336a6c374c0d66b1b361ad35a35a6b40d99b361ab6606b4d8e635b49ad1ad360d9b1ad0e6d61c7274b5368db51c1ad3635b1b341b3635b00
  decide +kernel

theorem part_llrllrlrrrlrlrlrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b63666d83b0db618ea6752c6ea46d3666b60ec0d69a6b358d9b0359b1acd686cd6703c96d26cd6336874b4f271b81ad358d5a9b3606ccd9b0d5b3035a6c69cb6935a35a6c1b3635b07338e4d66c7370e0d96b4d8366c6b6035b26d1a6cd9b0dc35a35b26d06ccd9b0d9cc1d2da6c4dc8e6cd6278359b478c6cd9b06c74b69b13720d69ad1ad35a1ad35a35a6b406b4da3698da6c5ad36835a6c66b535a1b638d8cd69b180
  decide +kernel

theorem part_llrllrlrrrlrlrlrr : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrllrlrrrlrlrlrrl part_llrllrlrrrlrlrlrrr

theorem part_llrllrlrrrlrlrlr : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrllrlrrrlrlrlrl part_llrllrlrrrlrlrlrr

theorem part_llrllrlrrrlrlrl : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrllrlrrrlrlrll part_llrllrlrrrlrlrlr

theorem part_llrllrlrrrlrlrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36368
  decide +kernel

theorem part_llrllrlrrrlrlrrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b436969b98b91cb4e5a0
  decide +kernel

theorem part_llrllrlrrrlrlrrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae4e74398da5ad58c6b646b4da0d9cc6cd83696b589ae46b9370752d5ac4dd235b0d9ad61b1ad06cd98d9b037199b4dc36706cc6b4d8d98d6c9ad1ad360d6c6c0d69b474c6b535a369c1ab94d6a36a6b0db1b1b1a6ad4d681b34e99b0d69c74c6b4da36980d6b1acd687368733986b6636872d6c4e5b623669b363683749b61b3981b398d9b074cec6637648da6b3586d8366c5b3349ae62da6b11d2e998dd20d66b1b361ad35a35a6b40d9b31b3606b93a68dc63699d2c6b91ad36835b1b0d9ad61b1ad1ad39a1d2d5b1372399cc3749b1b3606cd8da06d363636c71b1b360d69a36d1b1b31cb94dc8db1c1ad8d8d9b1ad81b36366c0d996cd8e619b4d8d98d726d1b4d836980
  decide +kernel

theorem part_llrllrlrrrlrlrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrllrlrrrlrlrrrl part_llrllrlrrrlrlrrrr

theorem part_llrllrlrrrlrlrr : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrllrlrrrlrlrrl part_llrllrlrrrlrlrrr

theorem part_llrllrlrrrlrlr : start.l.l.r.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrllrlrrrlrlrl part_llrllrlrrrlrlrr

theorem part_llrllrlrrrlrl : start.l.l.r.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrllrlrrrlrll part_llrllrlrrrlrlr

theorem part_llrllrlrrrlrrll : start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b9363635a6c35b17389b91b46bb136360d98e9ad1d4d5a1b39c1a3669ac6b4d8d9b066b4d63599ac8c366c731cb4d68d69b06b63686b364d69b30d730da6c1b2d99b30cd669b3636618367169ab46b46cd8b66c4d68d686b4d6356b0e56a6b46ad6066ea370dc6e831d2d4da35a6c356a6b62d1ab539720cd666acc6cd8d9b0474b5b13635a3726c6c366c5b389ad46b61b62d9b1368d6839356a72b61ab536715ad06cd8da6d07235a6c6cd1cb53635a6c19b33366c3599c6d330c0d6a6b51ab58d5ac0e4
  decide +kernel

theorem part_llrllrlrrrlrrlrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrllrlrrrlrrlrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b66c2e365b36163b3167662c3b259d98b1b4b6b10d9b1b85b1cd8d8b1b3635b360e366c7361706ccd9b0b68d9b1b36170d6cd166ad9b0b0369b0d9b1cd85b362762d6c46b987662d6c4dd235b06e38b671369b16ce2359ad0d9b1b616cd89ad8b59b11b36981b383696d49ad98d6c1ad8d3a741b666c3670d5ad863b2676630ea69d8b1acd6366c06c9d2ba535a35a6b4366b6166cd8b1d6336c4762cdb14e6a0d0d6c66b395c8e83696d49ad1b4d3707662cd6cd858e9674b0da99b58c6b906cd8d86ba4d8d68d726b4356cd85b36272ec46ce61d2ec4d8d6c0d6c6c1d34d8d98d726d36c1b4d360cd69b1b361ab94da35a730686d8cd6b1c0
  decide +kernel

theorem part_llrllrlrrrlrrlrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad8d39d0e74635ab4676629cb691cb69369a0d9b1ad8396d26b46b4d8752d6c4dc8d68da5d29ad06b6360d99a6b6366c3639d1b066cd8d98d69cc6cd830e67630e71b1a6b9368da6c1b31ad363663726c6c6b4d8369c1b3363665b30d699ac6cd8b6641ad0
  decide +kernel

theorem part_llrllrlrrrlrrlrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_llrllrlrrrlrrlrrl part_llrllrlrrrlrrlrrr

theorem part_llrllrlrrrlrrlr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llrllrlrrrlrrlrl part_llrllrlrrrlrrlrr

theorem part_llrllrlrrrlrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrllrlrrrlrrll part_llrllrlrrrlrrlr

theorem part_llrllrlrrrlrrrll : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d38
  decide +kernel

theorem part_llrllrlrrrlrrrlrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab58d5ac35672b472cdc5a0
  decide +kernel

theorem part_llrllrlrrrlrrrlrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b9539c56ae6c2d0e6adc71436a9ab58735728369c366366e15b46b61d2d3635b0738ad968d5ac3669b6169d2dc4733660731cb9390d5ad86731cb91d4ced18e7486b4e8b64d9a73617388d96b19e3631d4b56d841acd6399cc359ad1acd606cd8d6c1e5a3d43ad1ea0ea741ba4e35a35b26d0eb16b626e46ce61ba4e35a0d6c6d0d5a9d35a1ad368e9ad06d8d80dd471ba8e1a6cc6ad68d5cb4367169cad46b4e5a0e746b5a356ad033661cab6c7168d69b45ce3626cd39b0b66c436a72b4d9c5ce20d5cb46b4d686d4d66cb40da70f51c7aa38738366c6d17389cb6711ad35a1ad98b66c4dd2399cc1cae53568d69d2d0db1b16cd89b2d991cb4e5a07275356e28dab543a9ad1b56a0e40
  decide +kernel

theorem part_llrllrlrrrlrrrlr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrllrlrrrlrrrlrl part_llrllrlrrrlrrrlrr

theorem part_llrllrlrrrlrrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrllrlrrrlrrrll part_llrllrlrrrlrrrlr

theorem part_llrllrlrrrlrrrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2
  decide +kernel

theorem part_llrllrlrrrlrrrrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb4db168e5a6d2d0d969ad35c8b91b62d399cb91720
  decide +kernel

theorem part_llrllrlrrrlrrrrrrll : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8b66c4db16cdc2366cd8e60e96b631aec46cd35b1b40d5ca732d991ad686ce2d9c4d6c5b362366ce3980d9b1b8369b172c9b36370b5a6d11b358cd9b1b18dcc5ad621ab4e5728d9c5b26e362da6c41ab5a35a6b436b46b356a06cd8dc0ec5c6b66c2c6d4ce961b4cd6b18d721b362d8e6c6c5b0e5ad871b339b0b835b16c72d9b0b61d2ceb1606b4d86cb66c2d6c6b44e96b6623666d30ea5ada26e46ce60db1c5b389ccd8b6c6c46b4e5a1b339b0b59b13a5ad623666b6380da6c0
  decide +kernel

theorem part_llrllrlrrrlrrrrrrlr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4e5728dac3665b326ce2dc711ae668366d1b35a36b036636b472b4d9c5b388736b41b4dab0e6d0730d9c59b38b46ccd68ce71b1686ce62d8d9b1b616c3b31b361ad9b0b81ad358e5972b43665a6ccb46ce3336c71681b31ccb94d9c5b388d5ad0e6c6c5b4d89ad8b669b611b3366c70366b46b5a1cae53665cc8d66cb40e60
  decide +kernel

theorem part_llrllrlrrrlrrrrrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrllrlrrrlrrrrrrll part_llrllrlrrrlrrrrrrlr

theorem part_llrllrlrrrlrrrrrrrl : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b633666b618d96d235b1b49ce83a66b58c6e91b336c706b6336672c63666d8c0d69b1ad35a1b3660ea66ad68c6d8d66cb06b58d9a6ad836d06ad63366c718f25b2d623a99ab5b0c6ec906ce635a359ad1cce606cd366b4366cc0db1a73a1b8c6d4cd6b18d7235c9d341b3635b06cb6b135a369a6e0ea5ada26e46cd86d2d6b135a0d9b1ad80
  decide +kernel

theorem part_llrllrlrrrlrrrrrrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b62e66b1396b62366cd8d83a66b631b4d9ac1b336c7036716ce26cd8b71b11ae661ad8b59b44e96b9c2359b363980d9b1b60d66d172c9b366c2d6c6b446b68d366c71a3a66ad68872adc717388d69b16ccc9b336c2d69b441ad6366d30dac6b5a06cd8db0366b19e62c6d2dac46d2db136c686b62d8e6736168ec59ae62c3a59ad98b1b4cd6b181b3636c1e4b56b613748d9cc37649b86b60d9b1b616b4d89ad8b666d846b35b186d9a2d99ad137623666d3035b1b40
  decide +kernel

theorem part_llrllrlrrrlrrrrrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llrllrlrrrlrrrrrrrl part_llrllrlrrrlrrrrrrrr

theorem part_llrllrlrrrlrrrrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrllrlrrrlrrrrrrl part_llrllrlrrrlrrrrrrr

theorem part_llrllrlrrrlrrrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_llrllrlrrrlrrrrrl part_llrllrlrrrlrrrrrr

theorem part_llrllrlrrrlrrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrllrlrrrlrrrrl part_llrllrlrrrlrrrrr

theorem part_llrllrlrrrlrrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrllrlrrrlrrrl part_llrllrlrrrlrrrr

theorem part_llrllrlrrrlrr : start.l.l.r.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrllrlrrrlrrl part_llrllrlrrrlrrr

theorem part_llrllrlrrrlr : start.l.l.r.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrllrlrrrlrl part_llrllrlrrrlrr

theorem part_llrllrlrrrl : start.l.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrllrlrrrll part_llrllrlrrrlr

theorem part_llrllrlrrrrllll : start.l.l.r.l.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7a749c63b638e6363a583750cf4e743743474bb463d0dad84d95b326d711d2d5b18e06b5b0d6c35ad86b60e9c636c7266d34c76634e8f319c1ad8e36c635ac71b4c07b19c6c73c8e1e32d369b168d99b85b1d2f1036969b4cd1d38e9c1b8d3364d6c699b30d9ac669ad6336601d3a4e34ea69d5346c6b6c36c35b61b6074e35b1c3a720dc6789d64ad69c39c706ccb99a733474e3a7006ada746ad63a1cba61b30dd6199cd3c8d8e6b6186b969cb473303ba327974c6c680
  decide +kernel

theorem part_llrllrlrrrrlllr : start.l.l.r.l.l.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d4bb276687a8674e9c8d66d835a6d1ccd63730366741b63a35b61d0ecc9b56c0dd18e9b26d8d986ba9a1ccd8d9b0db1b1ccd1b335a06b63723a69b983a9d1ad8e806d6a6cb666874ec868f5196ad5b0ecc36672b1d9836b361d98e83b275a1e80753b8e374230
  decide +kernel

theorem part_llrllrlrrrrlll : start.l.l.r.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrllrlrrrrllll part_llrllrlrrrrlllr

theorem part_llrllrlrrrrllrl : start.l.l.r.l.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1eece0bc4399ac6e371c1b3d06b7435b343675b06ce6c06d9399788e71cbc9c35b301d3a4e33791c6b635b0d6b61ad701adb1d0dd03c55e4b9356b88e716b633a601b6c4eb9c35e3830ea76e1981d3726ce6c1cdc0e71ce0dbb2386e3835b4d86b8b68db1a6b6343c9b61d8e9b3036ae51ab8d96ce206ccd9b1ad8399d3a0d5cad46b4d99b20768dad89cb66358e5ad61b073a5ab535a036a6ce61cd6cb40366e1c6e361ae661b63b0d8e71b435ac1cd6c38d36c6d86ce0d69e46b4d671b30e71d3a03ac6d873b41d33d06d38db26cd983c6d873681b398cd69b2d91cce9d000
  decide +kernel

theorem part_llrllrlrrrrllrr : start.l.l.r.l.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cbd61c635b36361e3d0cd69b3661b3607d19356b6c70e9d43d181d46cd8e70d9c399c8d9b46cdb06ce36c1cce7036761b1b36361b3a743366b3586d81d3a723b273660d9d1d35cc0d9b1b686d3a74d0366d361b1acd99b2366b4d6c00e5a6cb9c61b6c4f196cf0d9ce83600
  decide +kernel

theorem part_llrllrlrrrrllr : start.l.l.r.l.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrllrlrrrrllrl part_llrllrlrrrrllrr

theorem part_llrllrlrrrrll : start.l.l.r.l.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llrllrlrrrrlll part_llrllrlrrrrllr

theorem part_llrllrlrrrrlrllll : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ae71bc4db06ce9c1e6278b638ec71c6d0d6c71b38ce6ce0e0dc7586ce9c07372b50db1d50e4dc665ae70e4e35c6986d8e4e36663b31c9d1e63306b71c635cb1b60d9c699b26cce9b60d9c36c399e1c981d5355cb236c766403b1b38b4db16e30dcc7278e46f318356ce2d1b638bc5359b85cd8dc2072cd4db1c9c6ccc36719b26ce638db18355b38d33646cccd535ce1c9c6b634c07b26ccba46f8a83aa6ae51baca07663a9b4d87668d9b074ea61d70ea6cc3a7606cd9c366c393671b3868d96d367066cce4d9ad830d5b36706cc6ada3b0d98794d3b3346074e3a70d639c66c9cce5c38dac61ad6c36c396b686d803ccb639c6c356ce2d1cd8dc2d3b1681cae5a3a67630d95adc33351d33353a666a00
  decide +kernel
