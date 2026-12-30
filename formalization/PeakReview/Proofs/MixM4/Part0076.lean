module

public import PeakReview.Proofs.MixM4.Part0075

/-! Mixed root 4, leaves 1493128 through 1512589 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrlrrrllllrllrrl : start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x72cd716d2398d96c9cb4e0d6a6b51b1acd96c8e60dc6c35c5b26cd68cd9b186cb4d9b16d21b2b9636715ad8b0d96c9b2b66c606cd836716cd89aad9b11ad8ba4d996b621ad4d728e56ce26b67107339c367306d8d86b62e9366e16b6236ce1d0d9ac66cd8c6b635a366b0d83665b389b38b6711d386b62e9366c5ad88dcc740db1b03569b2d91ae365a1b397239c35a6cb641ce361b4e365a3730d5a6b4b646b35a0d9b06cd8d9b0d6c674d0d9b1b36366c0da5c9aad6c46cd8db174c0db1c6cd8738da70371b361cd835b1726cd8cda46d38d96d06cd6335b18d6c5d26c36969b36336906cda3700
  decide +kernel

theorem part_lrrlrrrllllrllrrr : start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb64d9b19b3630d6c6d1b362d9b0366c5b389ad8ba4e1b2d9366c5b3630366b587360d6c71b335b0d6c1ba61b4b9366c5ad88d6c71b4b5b01cd8d8366c66cd8c6cd8d6c3366ce186cd8cdb18d9b19b36306b62e9366c5ad8c36c70d9b19b3631b38d68d9b0db01b4d8da6c3674e06cd8cd9b30d9b19b48d6c71b358da0d9b19b3631b36365a3366cc61ad8b66c367319b48359ac6b4d686cd680e56a6b62b651ad395a86cb4b66c5b493569b4ad41cb3568d6b0d6969ab691acd681b398b5b12d9b1ad3616ce62635b15ca6cd98ad6c50d9b1ad86d363568e66cc1b8d871b362d93666d386cd870c3656a6b62b946ad3656a1ad2d2d9b16d24d5a6d2b500
  decide +kernel

theorem part_lrrlrrrllllrllrr : start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrlrrrllllrllrrl part_lrrlrrrllllrllrrr

theorem part_lrrlrrrllllrllr : start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrlrrrllllrllrl part_lrrlrrrllllrllrr

theorem part_lrrlrrrllllrll : start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrlrrrllllrlll part_lrrlrrrllllrllr

theorem part_lrrlrrrllllrlrl : start.l.r.r.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b664d6c8b65b496ad9236c9b45ad936c88
  decide +kernel

theorem part_lrrlrrrllllrlrrl : start.l.r.r.l.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdc39c366c2da6b51b1b356c8e61b34d9a13673a1b361b3616d4d728d5b26b6710d9b836731ad8236c6e1cd86cd866b53569c369ab6439b46c6d8d8391b4d68d66b4366e0d6c6c34d966b66c46d8d996c86d35ca359ad90738da74367381b20
  decide +kernel

theorem part_lrrlrrrllllrlrrr : start.l.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1acd6b62366cb4369ad46cd6a0e67386cd8364d95ca6b62e4e1b2d9366c5b36306b366c5b239c356a6cb9381b8e0d6cd89ab5646b62e9399721ae53a35ac9ad0733a70d9b0726cd8b936c65b3623696b61ccd8b5b1836716b626ab71b11ad8b9365b3620da746b536874e369c0d9c0da6cb91ce1ad365b21b35a3639ac6c1b31b2d4d9b16cd8c35b46cb64356a6cad986b4d96c8366c1cb6635ad88d99ad8b66c0d59ad1b4d6c8369d1b536a1cce7036c6c366c71b362d9ac1b2d9b1ad81b2d98d9b16b623671b362d9ac06b64d6a356c9ab64369b46b535a81cda3700
  decide +kernel

theorem part_lrrlrrrllllrlrr : start.l.r.r.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrlrrrllllrlrrl part_lrrlrrrllllrlrrr

theorem part_lrrlrrrllllrlr : start.l.r.r.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrlrrrllllrlrl part_lrrlrrrllllrlrr

theorem part_lrrlrrrllllrl : start.l.r.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrlrrrllllrll part_lrrlrrrllllrlr

theorem part_lrrlrrrllllrrl : start.l.r.r.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d5a8d69ad0d9ad16b4d682d69ab46b35a1ad356a35a6b4135a5ad2d926ad3656a1ab4d96c8cd69b2d9119ab4d95a8d69ab435696d2e49ab4e56a08d66b46d1ad35a36b05b4cd9ad1c26b4d5a359b43569aad46b4d5a0b59ad1b61ad35a366b410d9ad1b361b3568d9b06cc6cdb0db0d9ad1b360d986b4d5b2366b4359ab51a6cd6343670d69b2d91b38d6d06ad395b235a6cb41b3606da3706cb64d9ad0e6c5b2359ad1b1b2d935a0d9ad1b361cb59366d06cc73370e359ad1b360d90d9b034
  decide +kernel

theorem part_lrrlrrrllllrrr : start.l.r.r.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8db0d9a738366366c71b3639b06ce0da6cc6cda1cd8cdc61b6361ad8d68d9b360d69b2d46cd68366c6c0e6b46e1b8b70735a370e6b46e06cb5a4d69ad0d9c9736235b26ad46b4d5b21b35a2d69ad00e67346b45b3639b0e71cd826cd8d8d98cd96b4c6d3661ad35a1c873398b719b8e1a3666c6b1a6cda39b0d9c9cd8366036c6d86d8dc1b4e8e9d80e4
  decide +kernel

theorem part_lrrlrrrllllrr : start.l.r.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrlrrrllllrrl part_lrrlrrrllllrrr

theorem part_lrrlrrrllllr : start.l.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrlrrrllllrl part_lrrlrrrllllrr

theorem part_lrrlrrrllll : start.l.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrlrrrlllll part_lrrlrrrllllr

theorem part_lrrlrrrlllrlll : start.l.r.r.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1acda36c359ad1ad82b699b58e14d59b4ad46cd5a1ab4d6c56a359b2b5056b35a35b0d69ab46b36828e9c6d3856cd8a6cd58d9ac366ac6cd60adb1b46d8da1435a6b46b686b4d5a366d05b58e35ac6d09ab4d6c56ca35a6cad4365a5b363629ab4d95a8359ab46b5a1ad3568d66b4096d8cdac62b66c5366ac6cd61b3568d9ac15ad8e8d6b46d0a0
  decide +kernel

theorem part_lrrlrrrlllrllrl : start.l.r.r.l.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ccd9b0da71b360
  decide +kernel

theorem part_lrrlrrrlllrllrrl : start.l.r.r.l.r.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2d359ad16b52359b4b4355a9b362da49acd696c82d9b2d1b361acd968d9ac1369c72e46cd873639b0da6d82da71b63611b363636c5b586d8ba4733981b362d9b1366c7316e36366c2366b1b46e36366c2e673106cd68d9b0d9ad1b36066cd62d93971b4b45b3588d969b362da4366c56ca6d38d9b0b66c4c6d2d359ad16b5208d9ac6d86cd68db05b64e8db1741b358b64e971d2d16cd688d969b362d690d695b29d33662d9b126cb4d66b45ad20b59ad2d1b35686b35a96c8d9ab410
  decide +kernel

theorem part_lrrlrrrlllrllrrr : start.l.r.r.l.r.r.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb4d9b16c8d66cb4365a6b35a2d691acda5a0b59ad89ad9686cd62d66c8369746d8b916cd626cd8d6c3669b360b65b1b2e4386ce62d69359ad1b586ad935ac1738da7086d8e36c742b67314d9a9b361b3936685b4e36c6d09b0e66b16cd626b62db2366c5b623a672e0c16b4b4d9b316cd88d69b362d90d9ac5b26b8d968b59ad11b2d366c5b208d66ad1ad686b4d64d6b41b58e36b1c1b362d936b1d1b53a16cd88d969cce62d9b10d9ac5b274b8e9722d9ad11b2d366c5b3620b569ad2d26cb4d95ad21acd6968b5a6cb480
  decide +kernel

theorem part_lrrlrrrlllrllrr : start.l.r.r.l.r.r.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrlrrrlllrllrrl part_lrrlrrrlllrllrrr

theorem part_lrrlrrrlllrllr : start.l.r.r.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrlrrrlllrllrl part_lrrlrrrlllrllrr

theorem part_lrrlrrrlllrll : start.l.r.r.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrlrrrlllrlll part_lrrlrrrlllrllr

theorem part_lrrlrrrlllrlr : start.l.r.r.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b6336b18ad9cc5366ac6b61b3568d9b056b68e8d9ad1b60a35a56ca76336c62b66c50dac71ad9385ccda625ad356a366d0d96ca6b35a0d9ad1b61b2d936b029ad2b653b19b6315b398a0d695b29ccda62b66c51ab535a56ca1b362da4b6c66d9385b3989356a6b4ad940
  decide +kernel

theorem part_lrrlrrrlllrl : start.l.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrlrrrlllrll part_lrrlrrrlllrlr

theorem part_lrrlrrrlllrrlll : start.l.r.r.l.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b68d8
  decide +kernel

theorem part_lrrlrrrlllrrllrl : start.l.r.r.l.r.r.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b62b94d66ce15ad8a395b49ad8ae50d9b16d25b362d9b126d2b5366c56d28335b1726cad6c472cd5a1cad6c4d6c56a35a6ad04d9b3619b3625b335a6c3366c49b362b694d9b315b36286cd8d9b0cd9cc6369b1b2d686cd9a1b0d8d99b3866cd896cd8d69b0cd9ac486cd8b5b136c56cd88d9b169b2b6c435b16cd85b362d926cada4d6c56a06c3569cad46ccd61ab4da56a35a6ad05ada368d66b46b609ad8ad4d9b15b4a365b49acd68b64366c56ca6ccd9c2b66c51b2b5366c56ca0b5a6ad1b335b06ad93695a8d69ab410
  decide +kernel

theorem part_lrrlrrrlllrrllrr : start.l.r.r.l.r.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad8b93695b6235a99cb683656b626cd8ad946b62d3656b620b66d31b61b2d35b17235b4c136c56b626b62b946cd8b6936c5a86cd8ad94d9b15b628d6c56cd89b362b65066d8b4d5a3666d8c366c5b272b6c46d8b4d5c82366b631b61b335b435b4c16cd8db0da5b341b36368db16cd835a66cb6c0d95b49b35a2e51b363636c5b3602d6cc6d86ccd6c35b4c10
  decide +kernel

theorem part_lrrlrrrlllrrllr : start.l.r.r.l.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrrlrrrlllrrllrl part_lrrlrrrlllrrllrr

theorem part_lrrlrrrlllrrll : start.l.r.r.l.r.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.l.l (by decide +kernel) part_lrrlrrrlllrrlll part_lrrlrrrlllrrllr

theorem part_lrrlrrrlllrrlrl : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2b5b14d5b28d95b29ab650d96b625ad926cad94e56ca0
  decide +kernel

theorem part_lrrlrrrlllrrlrrll : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b32d9366c66cd8c365c9b363366c4365b26cd8ad9b161b2d9366c5b3630366c366c6b46cd8b646d3365b41b2d9b0d9b19ad88d6c6c6d2d06ce0d9b1b361b36366c3366c6cb606cd8e366c6cb61b38d9b01b362d9b0d69a5b339c30d9b1ad8738d8b671ae01ae64d7323996cd89ccb664369b46b64d6a06e361b3366c3366c4d9b1ad37066cd9c30d9b16c9b336c6c3366c439c6b469b358c6cd8d9b0cd365b1b2d9187336335b1366c6b4d866cd98c0dc6c0
  decide +kernel

theorem part_lrrlrrrlllrrlrrlr : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b16d88da70d9b16ce26cd8b66c60d96c6cd8b5b11ce1b3635b1723a7039b1b0d9b16cd89b363366c61b3635b0d9b19ad886cd8b666359ad16cd630d96c9b363366c606cda37035b16cd874d2d6c61b36368d9b319b3606cd8ba63c65b30d6c5b361b4b5b181ad4da356cc9ad90da746b53681b6361b358d9b0d9b3619ad8c366cd86d8366c6ce19b398c6cd8d69b0cd99b361835b16cd86cd62d6c61ad9c36c1b358d9b0d99b3619ad8d0d6cd86d9c0366b3586d80
  decide +kernel

theorem part_lrrlrrrlllrrlrrl : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrlrrrlllrrlrrll part_lrrlrrrlllrrlrrlr

theorem part_lrrlrrrlllrrlrrrl : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b362b99b13671b4d866ce624d9b16b49b398ad66b10d9b16b49ce35c3399cc616d2b66c4e67316b62435a5a6ccd70b5b11acd9b1686cd8b64d6c56ce62365a6cd8b640d9b1ad3706c6ccd9b0c6b9366b0dc5ae436366c6b4da186d3636c6d0cd9b1366b1ad86cd68d66b071b3366c306cd8d9b0b98d9b1b2da1b0d9b1b3619b38d9b0c6cd9b0371b86b4d86c733670c6b9366b43716b6436369b1ad935ac1b01b8d86cd8b66b0d9b316cd88d66b1b361b362db10d9b319b3626cd8d96c3366c61b362d9b0d9b3866cd88366c0
  decide +kernel

theorem part_lrrlrrrlllrrlrrrr : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8cd9b18d9b19b3630d9b19b3626cd8d9b0d366b618359ad16cd631b362cd9b161b363366c6366c66cd8d039c6c35b1ad1b3661b36335b11ae6363666b61ad81b3633671ad0d9b19b3630d71ac6cd86cd8b5b106e360d9b1b361b36366c2d6c61b363a369b1b2da1acd9b01b362d9b0db1a5b35b0c366c6cd86cd8d9b0cd6e1c81ae64d68e65b3626ad90d69b46ae7135a81b6361acd9b0cd9b1366c6b4d866cd88d9b19b626cd9b0b66c4366c6b466cd9a31b36366c333666cb5186ccd9b0cd9b18d9b1ad3619b3663036c6c0
  decide +kernel

theorem part_lrrlrrrlllrrlrrr : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrlrrrlllrrlrrrl part_lrrlrrrlllrrlrrrr

theorem part_lrrlrrrlllrrlrr : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrlrrrlllrrlrrl part_lrrlrrrlllrrlrrr

theorem part_lrrlrrrlllrrlr : start.l.r.r.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrlrrrlllrrlrl part_lrrlrrrlllrrlrr

theorem part_lrrlrrrlllrrl : start.l.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrlrrrlllrrll part_lrrlrrrlllrrlr

theorem part_lrrlrrrlllrrrl : start.l.r.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b58d8d66b46d60b66d3135a6ae46cd86ae4e568d69ad05b638d66b46d4236672d1b3586d8e35b1b42d99cb40d69ab46b35a1ad356a35a6b416b358da35a6b46b5826ad3695a8d69ab4365a5b362da49ab4d95a82d69ad1acd686b4d5a35a6b411b63366b1c2d9cc4d9ad1ad86b4d5a359b416d8cd9ac6c20e4
  decide +kernel

theorem part_lrrlrrrlllrrrr : start.l.r.r.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad9356a35a6b435a6ad46b4d5a82d969ab91b39686b93568d66b413656ca6cd8ad9b146cad4d66b45b4a1b2b65366c56cd8a355a9b362b59419cad6c4d6c5728d6969cada43656a6cd8ada51ab64d95a82366c6d86b4d68d6c16d336c709ad935ac5b2366b435a9b2b651ad365a0b666b61b661ad35a366c10d96b49ad35a1b35a2d96c86b4d5b2359b2d0d96c9ad35a81ad365b235b1ab50d9cb91b1ad356c839b1b0d69b1b2d9b06cda706b4d96c8d6c6ad07363606e361ad368d9b0da6b473682d66d1b61ad35a36c1356a6cad946b4d5686ad4d95b28d69ab506b4d5a359ad0d5a6ab51ad3568183670
  decide +kernel

theorem part_lrrlrrrlllrrr : start.l.r.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrlrrrlllrrrl part_lrrlrrrlllrrrr

theorem part_lrrlrrrlllrr : start.l.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrlrrrlllrrl part_lrrlrrrlllrrr

theorem part_lrrlrrrlllr : start.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrlrrrlllrl part_lrrlrrrlllrr

theorem part_lrrlrrrlll : start.l.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrlrrrllll part_lrrlrrrlllr

theorem part_lrrlrrrllr : start.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x73ba6271ae9d0b96cc6b6c61b65b30f2d9c701b60dd335d2dd0e1e4304
  decide +kernel

theorem part_lrrlrrrll : start.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrlrrrlll part_lrrlrrrllr

theorem part_lrrlrrrlrlll : start.l.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4da39b4371c366d1a366cd1ccd8dc71cc1b635b306d36b236874e8db0d91cd630db346d359a6c86d36e41b38e706ce70d61ad36635366d1b61cd3706cc36c66cc6cd86cd86d9b0ec39b1e0e71ce86d839b1b0399b1735a374372706b4d98d9369ab6646d356c86cd939b41b8e0356d358d46b4cf19cc6cd0d6cc1ad9a4da6cd98e40da96e649ab594d56ce28738b97480
  decide +kernel

theorem part_lrrlrrrlrllr : start.l.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74db0ecc6d9b0366e83747a86cd83671b0e5c9ad0d69c9d3661b8d9b0e5b8c7363606cd35b0dc6c6b1b8d8dc701b63a730db31ce366c0d9b4e9b301ad9b0d6cd836cc6b6683a7473a06d39c8e703c9b71b07763a074ecd0e9dc6c07c8cf47a06cd8d86cdc3626b4d8e6c6c397272d986ce7437035a6ce635a1b370d9b0d99b0d9b386cd80e6cd8d86b6c4d9cea1b81b38ec3670d6c6c36c71ad8e86d368d69ad4399ce00db361b2d63639c6c1b9c6c3666c6b63606d98e6cd836b4d86b4d39c6c036cc6d86b670db3074e3a740e6c5b935728c6cb640
  decide +kernel

theorem part_lrrlrrrlrll : start.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrlrrrlrlll part_lrrlrrrlrllr

theorem part_lrrlrrrlrlrllll : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd2b66c536715b3628d9b15b3629b362b66c50d56b29aad946cad94e656cca0
  decide +kernel

theorem part_lrrlrrrlrlrlllrl : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d35a4d9ad43719ce436635a9b32d9a61b6365b21b4d5b2366b506e38366c6cb66b06b3671b3606cd6a366d81ce8da9b50d9b81b8d86cd8d9b0d9b1ac6cd8da7035b386b670366c66cd8c6cd8d8e4dc6e1b361ac0d9b31b362d9b11e4e86cd8d9b1b360ecc7660366d686e035a6b526d35a87362dc86ad355ad235b2d0d69ad46b5a06cb664d9b1b361e4356cc9b362e71b1a0d9b661b1b4d6cc60dc70d9b19ad26e370e70d8dac71b8e1a1acb5399cc66cd8c1b2d64d9ac6733634356a6cd8cd9b181b8d80
  decide +kernel

theorem part_lrrlrrrlrlrlllrrl : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b5a4d9b196b4d688d969ad358b66c435ac9b2b6651ab4d56cd883659b362d691ad65b06cb4d9b16b48d6cb40dd1b87386cc5b58e8dc70d26b4d68d6a6b439b2735a0dc6c365b26b46cb35b3621ad4d68d69ad06cd826d8e8e70d8b99cc64d6c9ad1ab35b3621b4d68da6b41b3616acd6b235b34b90d66b46b5a8367086cd8ce66c68da6e1ae1cc735a39ad0da6e0d9b03366c696cd8c9b68db439c36639ad1b5a1b68db06cc21cce632e71ae1359ad91ad9686b35a35ad06cc5b58e8dac74348e71ae16cd89b65a3a8dad1d60d8b96c72d10e673196cd8a6b35a36b439ad1b5a0d8b6b1c6d63a1a46cd2b66c4dac746d63a1a5b398c80
  decide +kernel

theorem part_lrrlrrrlrlrlllrrrl : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x738d8d9c73835c9cd86ad687368e6b437273603666b4da1ccd69b40d9b87386cc6da36c371b83661cd8da6c371b60d69ad1acd7321cd68e9ad03671b3636c0366b1b361ae358b671ce1c86b6636cc1b36366c366c6b1b8dc3a7035b361ada700dc6e57286e0e6d1b5a1b8dc1b31b58e36c74361ad35a35a6d0da6b46b4da0d9b0d66b46b35a1ad35a359ad06cd81b638db1d0cd9cc636c6c6ccdb06d358d9b06cd86b636c366c6d83606cd8e70e63671b361b0d72735a1b8b5c86ce1b35a366b435c9cd68366c0d9c73869cce631b368da6d0db47368366c359ad1b586cd68dad06c074dcad0dc0
  decide +kernel

theorem part_lrrlrrrlrlrlllrrrr : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ccad9a5366c69ce36344d95acd89b3632e66c64356a6ccb66c616ad53665b3490d66b16cd89cce632d69ad11b362d935a6b45b39886cad9b1366c65b3628d9b16c9b362b66c40
  decide +kernel

theorem part_lrrlrrrlrlrlllrrr : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrlrrrlrlrlllrrrl part_lrrlrrrlrlrlllrrrr

theorem part_lrrlrrrlrlrlllrr : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrlrrrlrlrlllrrl part_lrrlrrrlrlrlllrrr

theorem part_lrrlrrrlrlrlllr : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrlrrrlrlrlllrl part_lrrlrrrlrlrlllrr

theorem part_lrrlrrrlrlrlll : start.l.r.r.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrlrrrlrlrllll part_lrrlrrrlrlrlllr

theorem part_lrrlrrrlrlrllr : start.l.r.r.l.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1e334d9b0d9b0d6a6cb6646b4d5b321b4d69366b507370d835b66866cc738da361b370d86ccd6c366c6e360db36371b0366c6d1b59b36035ca6b51ab664d5b388738e9b40dc6e535a8736035a6b546d35a8734e6d06b593656cca356a6ab59b10d69ab546cd6a072cda6c68e6f21b0d9b1a5ce36349b3639c398db46da1b361b3831b3634b9c6c724dc6e1ce1b385cd68dad90dc6d8366c21b2d998d9b1b361e43355b329b334e71b1cc2039b26b4d98d986b4d98db19b31b36361ce3606d3969c8db31cb3968dc6c0356cca6ab6651aad9b14e656d8d8a1b4da8daa6b540
  decide +kernel

theorem part_lrrlrrrlrlrll : start.l.r.r.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrlrrrlrlrlll part_lrrlrrrlrlrllr

theorem part_lrrlrrrlrlrlr : start.l.r.r.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccd6371c730e66e1cb45b35a39b0e6c6e0e43666cd86d8f0d639ad1b686e380d5b326cad71ac46b6365b3483a6d1b536a1b8dc0e6b46d86e4e1b58cdac706d356c8d9ab4366b473682d69b2d26b356c86cd5a2d66b2073398d68d66ad1b5a1cd936b41b58e36b1c06cd8b7271cb839a6e1cb85b368e6c39b1b823669ad1b8b68d68d6c9c6e2e01ad35a35a6b4369b46d3680
  decide +kernel

theorem part_lrrlrrrlrlrl : start.l.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrlrrrlrlrll part_lrrlrrrlrlrlr

theorem part_lrrlrrrlrlrrlll : start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccb69b12d5b389366c56b3629b38ad9b1435cc9b516ad9b12d5b3890
  decide +kernel
