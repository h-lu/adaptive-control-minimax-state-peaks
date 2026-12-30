module

public import PeakReview.Proofs.MixM4.Part0129

/-! Mixed root 4, leaves 2550930 through 2570229 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrrrllll : start.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x73638d98ae71c6d8c66366d1b361ce366c15b3639b0d9ad1b360cc35a5b3366266b4b666ce130d96e3459b4e34da6d1ce0b1b2ad99a50b9b1c6cd8e199b3366c6367186cd9b0e6c366b1b36c0d339b1b1ce36c6d0d9b06cd8d81ad3352d96b46d8b9135a5c9b4a6ad935a366c5ad086cd8d8d93566cd86d4da0ccd9b86c6c9b366d0d9b0d5a6b06c6c3667256ccd92c18d56ad255cb4b65a728a8
  decide +kernel

theorem part_lrrrrrrlllrl : start.l.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b2d9a4d9c6ce16cd8dc6c2356b26b35a4359ad3585ace5c72d09ab590b9a71cb1cd8ce586b9368e5c9ae4366c6e1cb64d681acd6b0d6d072d2da71cb84da6725ad3635a6d08d65ac84
  decide +kernel

theorem part_lrrrrrrlllrrl : start.l.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b8d8d69b0b5c9cd8738b710e5b27361b362dc45b35a36c396c9cd82369b1b2d1b8d8d69b06e36371b0b669cd86e2d90366c738d856ce39c6c29b36370d9b1cd832e6c6c6cd8e6c191b33962d9c72c4d9c6e3615cd8dc3716b420d366c7361b364d9b06cd8d9b0d9b46cd81ad3568d9b0d9ad172d90d9ad1b361ad356a369ad01ce370e6c73839b1ce1b3639b0366c7361b39366c1b36366c366c6cd806cda39c396c9cd82d69ab51b35a1ad35a2d96b48365b26cd686cdb0b66c45ad2d69356a6b48d96cd896b4d68835c9b46cb46cd8d9b0d96c1cd8dc366d1ce0b69ad1b3686d35a2e5b48068
  decide +kernel

theorem part_lrrrrrrlllrrr : start.l.r.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1acd3666a3666d3616b4dc365b20d99a6ccd43667256b4d39626ad42e71c731ce38d9873639c36727360d9b1cd86cd8d9b01b8e36639c6c6ce072e4e4d95a369ad46b46b4b90d5ca18
  decide +kernel

theorem part_lrrrrrrlllrr : start.l.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrrrlllrrl part_lrrrrrrlllrrr

theorem part_lrrrrrrlllr : start.l.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrrrlllrl part_lrrrrrrlllrr

theorem part_lrrrrrrlll : start.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrrrllll part_lrrrrrrlllr

theorem part_lrrrrrrllr : start.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e5b9356ce0de6431d18
  decide +kernel

theorem part_lrrrrrrll : start.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrrrlll part_lrrrrrrllr

theorem part_lrrrrrrlr : start.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd6f262742ece7836366c6b38d86c1d9ad98dc8674d8ea799a0d81b0d56a9b34ad73146ab591aae59335a16b2e668d99ad17336623596cd0e6695ad29ab50c6ccd8ad9c6cd8539a6c73867363639c6e0d1b0d695ad29b362d731a383656ccd89accb66c6c47386ad64d9973362360cd99b3615b8d8d96d09cd8d8d9b1b834b71c736370661b398b673135a6c6cb685b3635a6c21b36366c2b671b8d85366c6e1b3705736370d9b1ce0c8d695ad29b33670ad99b3850686ad5366c5ccd88d6d0da6d19ac34d56b46ce62d9b11ad8d6c1ad668b5b35135a86a1ad4cd5b270e5c98d699c8b995738e34a6cd8d8b9c7386cd84e1ab662d66ce3613872d693636a44d955ad4aa0
  decide +kernel

theorem part_lrrrrrrl : start.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrrrrll part_lrrrrrrlr

theorem part_lrrrrrrrlllllll : start.l.r.r.r.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b369ad839b46e0d69b46cd835a6c369ce1b36c6cd81ad4d7235a6d06ca39b46e1b386cd731b360da6b61cda072e4d686cd8e66c369ae60d9b61b836731cd86d35b1b36035c9ad0366c6c6cd9b4366c1ad361b4d6c39b4371b0da6c6d366b6035a6c1b38d39b61ce1b360d9b61b439b46e1b386cdb1b360d9b61cda06b4d80d69ad46b53686cd68d9ad059b35a35a6b435ac6cd682c6b939cc369b0d96a9b62d6c472d9367483670d96c9cd36c61ae4e7306ad4d9b16ca8d56a6d8b5c41a86d36366c359ad1ad0ccd5a9ad1b5361b35a366b4198db1b361b4db06e3706d368d86b4d1b4d8d9b4d6c0d6a9b3a46d36836502
  decide +kernel

theorem part_lrrrrrrrllllllr : start.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b61b0d98d9b473686cd86d36366cda06ce0d99a6d8dc361ce346e363670d9b635b07368e7039c6c0d99c9a6ce366c6c346cad9368d94d96c96ad26cdc2d940d66c6c9b2d9358d6c9b41b1b366d0d8d64d71b4db0e6d06cb6635c0d5b306ce364cd99b26a0c
  decide +kernel

theorem part_lrrrrrrrllllll : start.l.r.r.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrrrrlllllll part_lrrrrrrrllllllr

theorem part_lrrrrrrrlllllr : start.l.r.r.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0db1c2b66c6cd86d8db05366c6c6cd8d86a6cd8d9b0da6d1b360d0d99c9b3636706672e4d9c6ce0d683666e3459b4e34da6d1cc2c6aad9c6942d9b46cda1b636c15b36366b4366d82c6d36366c366b46d368333569ad1b5361b35a366b41986cd8d9b0db1b360ad9ad1b4da1b6366c16366d86cd86d36366c199b4d8d9cd835a6d1ad368330736362ce71b14db1b361b36166d8db0e6c2c366c6c56cd8d8b1b36366c36c70b366c6cda1b36c1604
  decide +kernel

theorem part_lrrrrrrrlllll : start.l.r.r.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrrrrrllllll part_lrrrrrrrlllllr

theorem part_lrrrrrrrllllrlll : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrrrrllllrllrl : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b58d9ad0d9b60b36c6d61cd853996a6cd8b66c46ccb54d9b19b3621acd56a3569b38b5419ad36716a356a6cd8b950d9ad1b356830d66ad1acd5a1b635ad059b35a366b4369b60b1b32d9935b19b3630da5ac9ccdb18356a6cd8b6711b2d4d9b16cd88366355a9b362d9b11ccb54d6c66cd8c1ad355a8d5a6ccb541a0
  decide +kernel

theorem part_lrrrrrrrllllrllrr : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b2d4d6c5b388d96c9ccda435a6cb51ab4d96c834d5a6ccb646ad4d65b321b3568d66ad4163a69b631b63a686ce639c1b362d9b1366c69b3630d6c66cd89d34db1a06b4d86cd8cd9b13b1c9ad8d0e99b631b98e9a0d996a6cd8cd9b11b38b664d9b19b3630369b035c9ce61b4d86b5365b235a6b906ce1b2d5399b2396c9ce60d5a6cb51ab5365b20d46d35cc6cdb036c6cd86cdb0399b4c73987398e7035c9b436731cd8736366cc733606b62d9c4e9c9b634399b4c74e681ad3680
  decide +kernel

theorem part_lrrrrrrrllllrllr : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrrrrrllllrllrl part_lrrrrrrrllllrllrr

theorem part_lrrrrrrrllllrll : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrrrrrllllrlll part_lrrrrrrrllllrllr

theorem part_lrrrrrrrllllrlrl : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrrrrllllrlrrl : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d96a35a6cb64366b46cd683359ab51ad356a1ad8d9ac18d9b16cd89b98cd9ce186d2d6c4e674c1b32d94d9b16cd88d9a5b326cd8b66c41b31b362d99399b19b3630d9b16cd89b63366c60d5a9b362d9c46ad4d9b16cd88390d69ad91ad3686b5a36869ab4d5a8d6a6b50d9ad1b35a831ae4e6c366c356c9b2db11ad0d98da5ad89ccdb186ba4e6c1b2d4d9b16cd88d96c9b4b5b106cc0
  decide +kernel

theorem part_lrrrrrrrllllrlrrr : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ae4e6c369b0d5a9b4b5b11ad4d720d9c365b27336986b939cc1ad4d996cc8d5a6cb5906cc366c6cd86d8d9b381b635cc39b41ccdb18e730da7306d36c36873a639c366c6e361ae6366ce035b19b3631d34db1a1ccdb18e73035a6c0d9b4db0736361b4d8d9b06d361b4d8d9b4d6c0d69ae46d360da6c1cda363670d9ae6366c1b4d6c39b40da6d86e0d6c6cd86d36c1cda3706b939c366b98d9b01ada3680
  decide +kernel

theorem part_lrrrrrrrllllrlrr : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrrrrrllllrlrrl part_lrrrrrrrllllrlrrr

theorem part_lrrrrrrrllllrlr : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrrrrllllrlrl part_lrrrrrrrllllrlrr

theorem part_lrrrrrrrllllrl : start.l.r.r.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrrrrllllrll part_lrrrrrrrllllrlr

theorem part_lrrrrrrrllllrr : start.l.r.r.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad8d9b0d9b0adb1b61cd8535a6b46b4d686cd68d66b41a6b4d6a35a6b4366b1b35a0c366c6cd86d8db056cd8d9b0d9b60a6d36366c35a6b46cda0e4d69ad1b4d86cd68d66b41a0dc6c59b38a6d8d6c35c8b66d1b858738d2ce71b16366b1ad86cc5b636c39b0b02d9b61ce15cd8d8a6cd68d66b436c6d82cd6c6cd61b36851b6366c366c2b69b61cd8535a6b46b4d686cd6366b4166cd68d69ad0db1b3582c1b32b66539b1b15b8d8a371b15b38a6d36c39c2cd9b1b8504
  decide +kernel

theorem part_lrrrrrrrllllr : start.l.r.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrrrrrllllrl part_lrrrrrrrllllrr

theorem part_lrrrrrrrllll : start.l.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrrrrlllll part_lrrrrrrrllllr

theorem part_lrrrrrrrlllrlll : start.l.r.r.r.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae4d68b5a9ad4366d1b856b4d688d96b626b645ad935a26b6366c369ad82b66b61cd850d5a9ad46b4da1ab94d5a8d5a9ab506ae5356a356a6ad43696b626b645ada4d688369b46cd86d368b69b41ab535a8d6a6b435b26b45ad36886cd8d9b0d6a6b46cd835a9ad1b4d86ad4d5a8d6a6b500dc6c731ad8d9b0da6b60e6c6e06b4d86b6366c366d839b46c369b1b4db1b36035a6c1b38d8d9b61ce1b360d9b46e0e6d1b86cd86cd8d9b0db1b360da6b61cda07363606cd8b69b0db1b616cd88b6c6c6cc6d366b60db1b819356a6ad46b535a86d8dc2b5a6b4472da4d722d69ad1369ad86cdb05736370a034
  decide +kernel

theorem part_lrrrrrrrlllrllr : start.l.r.r.r.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69ad1b360d6a6b46cd86b4d68b5a9ad40d9b1b361b4da366c1b4d8d9b0d5a9ad46b4d680db1b1b3636c1b36366c369b1b3606cd8db0d9b1b360d9b1b361b36366c03671b36361b26cd8d8d9b3686cd8391ab535a8d69ad0d9b16ad4d6a0d5ca6b946ad4d5a86cda39b42dc6c506cd8d68d6972366c5b26cd8ad9b10d9b1b361ab64d86b535a8d9b0d5a9ab51ad4d6a00e4
  decide +kernel

theorem part_lrrrrrrrlllrll : start.l.r.r.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrrrrrlllrlll part_lrrrrrrrlllrllr

theorem part_lrrrrrrrlllrlrl : start.l.r.r.r.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b361b360d3366d1cd86cd86b4da366cd81b263666e36361b3635c1cd8dc36635b1a6d35b06cd8dc0e4c369b1cc6cd8b645b4dc2d9b1366cd85b36231ad368d9b0da6d16ce235a6d1b4d86d8dc2d69b418369b1b361b4d8da6c1a66d4da35a6d0d69ad1ad36834c6e36398d9b35b06d8dc0d726d0d6c69b36c1cd8dc1b4d8da6c1b8d886cd8d8d9b1b360ccd9b61b361ad368d9b07263666cd8d86b4d86d8d8e6369b346cdc0d3034
  decide +kernel

theorem part_lrrrrrrrlllrlrr : start.l.r.r.r.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8b64d95b28d9b16c9b362d9b11366c6cd86cd8b66c1ad4d6a369b0d9b15b3620d9b1b2e46cb9b0d9b16c86cd8d9b1b0d9b1b61b36366c03669b36361b31b363670d9b1b360d986ccd9b1b0dc70d9b1b1b36c366c1b4e073398ad9b1b363614d7269b2d8d9b16c8834
  decide +kernel

theorem part_lrrrrrrrlllrlr : start.l.r.r.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrrrrrlllrlrl part_lrrrrrrrlllrlrr

theorem part_lrrrrrrrlllrl : start.l.r.r.r.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrrrrrlllrll part_lrrrrrrrlllrlr

theorem part_lrrrrrrrlllrrlll : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrrrrrlllrrllrl : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x736366e1ccd8366c6cd86d8d9b0396c9ce61ce4e7035c9ad0e66d31ce61ce639c1acb54db19ad88d96b26ce981ad36836c6ce61cda1cda361ce6366ce1b3360d9b873361b635cc06cd8d9b0d721ccd8dc6c36731b367035b1b36706d36c0e69b631d3987398e66d86ce360396c9ad0369ad87361b8e1b366c6cd835b1b361b36c072d935a1b36366c35b1b360db1ad8736839c9ce1cce7039726b41b8d8e635b1b3706d36c1cda37036c6cd86cda0db1b39873686da361ce6366cc73360d9cc73361b4d7301b635b0d680
  decide +kernel

theorem part_lrrrrrrrlllrrllrr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cdb0dc366366c6cd86b6367306d8d9b0e6d036c6b61b360d9b1b361b6366c1b635b0e6c1ce4e70d9b36366e01adb0d6836669b635cc39b4371b06b6366c366d06d36c370dc70e66d8738d86b6366ce06b636738366d80db1ad873603671a6d35b0e6d0dc6c1b368dc1b4d6c39b0dc6c366c6cd86b6366e06d8d9b0d9b60366c6e06b94d6a356a6b50da5ad89cb691ada535ca0da5ad8a72da51cada5357286b98d9b60da6d833696b989ada440
  decide +kernel

theorem part_lrrrrrrrlllrrllr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrrrrrrrlllrrllrl part_lrrrrrrrlllrrllrr

theorem part_lrrrrrrrlllrrll : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.l (by decide +kernel) part_lrrrrrrrlllrrlll part_lrrrrrrrlllrrllr

theorem part_lrrrrrrrlllrrlr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb6935c8d69ad0db1ad873685cd8d88db1b361cda19cda3631b36366c36c6cd8336c6cd8736860d69ad1b4da1cb6c4d7235c9ad072da4d7235c9ad0db1b361cda19cb6c4d6c80da9b46d361ad35a35a9b506ae535a8d6a6b50d9b61b85ab94d6a06d36366cd835a6b46b4da0d6a6d46b4da1ae4d68d5a9ad4039b61b86ce1b35b1b360db1ad873681b368dc1b36366c36c6ce60da6b61cd836727361b4d9b1ccd80d6c6d06cd8d8db1b3706cdb07368d836c6d87360da6b61ce1b8d86d366cc7336c0d731b361b4db01b4db0e701b3636366b61cda1b360e71b0d9b61b86cd86d35b1b360da6b61cda06e360d99b8d8d9b06cda3706cd8d8db1b361b36c1cda360e6c6c034
  decide +kernel

theorem part_lrrrrrrrlllrrl : start.l.r.r.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrrrrrlllrrll part_lrrrrrrrlllrrlr

theorem part_lrrrrrrrlllrrrl : start.l.r.r.r.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b9398d9b0d5aa6b646d4d835a6c365aa7391b94e61ab4d96a356a72d90698d6c6cd86cdb06cda3706d39c366d8d9b01cb64d687339c366c6cd86d8d6c0e5b2739873939c0d726b40d9ad87361b361b36369b36072e4d686d3636c69b36835aa6d1b4d836631b8e3636c6cd86cdb06d8d8365b26b436c6cd86cda1b6361b3635b1b361b4db01cb64d680d69ad1ab4d686cd8d9ad059b35a35a6b436c6b60a72d4e72372730d5a9ab51ad4e5b20da70d5a9b2d91b2d535c86b3568d69ab50661ad4da366c366b46b4d68333569ad46ad4da86cd6366b4198d9b1b4d9b0d9b41ad368da6c1ad361ae4e6366c35a9cb51ad4da0e4c0c
  decide +kernel

theorem part_lrrrrrrrlllrrrr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x736370d9c366c6cd8e6c0d69b4366d35b06cd8db06d36366c1ad36836669b4d6c39b4371b06cdb0e706cdb0db0d9c366b6366c1b6366c39b60366d1ad0399a6cd8d9c1b8d8736370d9c366c6d8db035a6c1ab66c6c39c6c366c6c6cd6c39b4371b0738d80d69b1b361ad35a369b41b26b4d68d6a6d0d9ad1b35a0b1b36c6cd8366d86d835a6d1b360d69b0da731b361ad396c8d69b41b4d81b39b0d9b0d9b1b360d98d9b1b361ad368da6c1a8d9b1b1b366d0d9b06b4d86cd6c39b4371b0da6c6cd9ad80d69b00c
  decide +kernel

theorem part_lrrrrrrrlllrrr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrrrrrlllrrrl part_lrrrrrrrlllrrrr

theorem part_lrrrrrrrlllrr : start.l.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrrrrlllrrl part_lrrrrrrrlllrrr

theorem part_lrrrrrrrlllr : start.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrrrrlllrl part_lrrrrrrrlllrr

theorem part_lrrrrrrrlll : start.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrrrrllll part_lrrrrrrrlllr

theorem part_lrrrrrrrllrll : start.l.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e8ccd999b26cd8dc706d935ccd81d30d6ce346e8cce71b86cf01cde3306e8c766c6cd86cd8d9b03ad36366c371c6b680f3638cd9b1b36074dc6e1cda3c1ad36369b00ecb6c706d9b8731b636c06e66356cd8e600fa326b73a38d1e3339c6e1cda381ceb06e8c0
  decide +kernel

theorem part_lrrrrrrrllrlrl : start.l.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x73a8cd3a6d871a74e8ec7439c74db01ce3b1ad83a6d86e0f466ce366366c6cd81d8e8ec7406ba6d871a359ce3b1b983a6d8701b7198d5ce3a6d839d1c0e75035b6366c3743d1874db0cd3b1d878e8738e7601d36e8cc1d36e8cc3874ec74d1d8ec1ce3706b33598e9b1d8d0e6731d8ec03b1d8d358ecc74d83a74d1d8ec0e56a6cd8cd9c61b3353a69ad8d00f635cc370f18e9d1d63b074e3b1ae601d3b1d1b635b81b635b0dd0733663cc74d839cc763b003d35b0f0d367386ce9b601d4e71b635b07635b0dd06b4e70da73806bb1ad86e1b0f46674e8db1ad83b1ad86e800
  decide +kernel

theorem part_lrrrrrrrllrlrrl : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x74f38e70e71ce0dad46ae6c07c9cb9c1baa079c73b06e8c73639c39c6e03ce39c39c74d6c0d57361cd4e700766e878c6d36366c0f34e70dc736c0d5ad1ad3680d6cdd0f1874db0e34e9d1ce1b8e7401b370ea9b56a1b3983671b363b03ac6ad4e66cc35a738356ad46ad35a81d8ea9aae66b0738ea80eb1ab6a369b0da9ad681d8ea9b5a86ce701d39c738738d86b539a369ce03a6b539cc39c738356ad46ad4d6800
  decide +kernel

theorem part_lrrrrrrrllrlrrr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x74f36c3c34d9b1b39b4076366c6cdc1b368d9b01ae6d871a37466738dc366e01b6663999b36367039d41ae71b1b30d69b46cd86cd68d9ad0366e4e586ad6a35a6d0da9ad680ea738e70d9b0d69cd86d39c06b719a39a738738e706b4d68d69cd00e9b36366c366c6c1d6369b1b361b35a366c077199b36360e9b39b60dc6366c6cd800
  decide +kernel

theorem part_lrrrrrrrllrlrr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrrrrllrlrrl part_lrrrrrrrllrlrrr

theorem part_lrrrrrrrllrlr : start.l.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrrrrllrlrl part_lrrrrrrrllrlrr

theorem part_lrrrrrrrllrl : start.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrrrrllrll part_lrrrrrrrllrlr

theorem part_lrrrrrrrllrr : start.l.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ba6e746619a374667a3339c6e1d35b0e0e71b1ce31d6ce30e9c6e036b1adb1b361ba1e8c0ea6ba69e868780de43e44
  decide +kernel

theorem part_lrrrrrrrllr : start.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrrrrllrl part_lrrrrrrrllrr

theorem part_lrrrrrrrll : start.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrrrrlll part_lrrrrrrrllr

theorem part_lrrrrrrrlrll : start.l.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b368d8e63366b1b1ad361a369b1b4da1ce39c19acd68d9ac35a6b46b4d6834366c6c6d3866cd8d9b0d726c350d99a59b4da35a8e626ab950b66c6cd8db06b1ae361ac9b398d8d99b1ae46c39c6c686cd70db1b46cd8db0396c6cb91b35c0db1b0da71ad98da1b3986e3970d6c6d1b33635b301ce39c366c06cdb1b4366c366c6c364d9b1a6cda36d0d8738d8d06ad5356cd88d96c8d5b26d0d3699b51ad8cec721b8cdb06b58b59b3618d5a86c8d6956cad04e55cac55cab568a8
  decide +kernel

theorem part_lrrrrrrrlrlrl : start.l.r.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce38d58e71c6cc3716b46cada46cd8e6c39726ce40dc71ac738e3660dc66cc66ccd98d46ab50b9c71b31b363636706cd8e6c366b46cd8366c6cd86cd68d9b01ce38d98e6c6c6b6381ad35a4d6a36c5ca3569ab46ad1b2d9358395b2868
  decide +kernel
