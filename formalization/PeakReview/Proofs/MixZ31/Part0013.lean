module

public import PeakReview.Proofs.MixZ31.Part0012

/-! Mixed root zero, proposed leaf ranks 28701044 through 28723495. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrlllllrll : start.r.l.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce35b0ed0d8d8dd346e9a1b4e1b361b0eb1d61b2d6c35ad81b8d69b0d9b35a06acec366c1d6b43ad68366cc6cd69b039d1b363666cd806c7666b0d8ecd8e70d9b08d6ccd9a1b1ad99b30d83a731d63661da370eb61b3a03a69c9d9a363b31b06d368eb1b31d63980d83b156e2a6cd9b0d9b360d9b1d82d9b1b3c61b39b06ce6cc39c10
  decide +kernel

theorem part_rlrrlllllrlrl : start.r.l.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b366c3ad83b1d82d9c6cd687363686cec3984d5aa6cd8b671b4c46d3c86d4db23986d6936ccd2366d0d9b3816ccd2d366c65a8d9b1cc6cd8d85b26cd68d9b0d9b1b0b643566ab51b334b4e71c6cc5b20d9cc6cd34b5366c65a86cd8d566cad408
  decide +kernel

theorem part_rlrrlllllrlrrl : start.r.l.r.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b34d8cd99b1b3618d9b1b1b36361b336367066b35b0d66b4359ad86cd6830d6c9b64366c5b363626cd3636668b5a6b46cd86cd68d9b046b536c8365b1ada1b33536368d9ad1b1b361b41b35a6b439cd81ab359b16cd8d988d9b502d9ae1b1b8d86b46c73b30d70d9b0d99b3446ce366d83666cd835c6cdb06cd9b0368d8e766c1b63cc1ceb436c7073b30db1d9839d61b63c06b61b06cd8d9c2d4dc6c6b46c6e0d6c6b61acd686cd9b0d9ad05c9b38d9a3666cd0dc6ce1b3660cd81ad9b30d8f3a36366d1cc30dc6b46b46cd86b61b1aecc35c35b0d99b34360ec6c75a39b41b36366c38d8d71b1b346d1b804
  decide +kernel

theorem part_rlrrlllllrlrrr : start.r.l.r.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x73a365c6b60d9b358739c0d571b360ec7586cd8d99b3606cd9b02ecce49d9c6c6cc6c1ad6c363ccd8e71b0c1cd8eb30f1b1ad690754f2b0eccd1b1d9b1b1b386c0e9c74e63ad34070
  decide +kernel

theorem part_rlrrlllllrlrr : start.r.l.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_rlrrlllllrlrrl part_rlrrlllllrlrrr

theorem part_rlrrlllllrlr : start.r.l.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_rlrrlllllrlrl part_rlrrlllllrlrr

theorem part_rlrrlllllrl : start.r.l.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.r.l (by decide +kernel) part_rlrrlllllrll part_rlrrlllllrlr

theorem part_rlrrlllllrr : start.r.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x766e18f48f66c4799b860c
  decide +kernel

theorem part_rlrrlllllr : start.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_rlrrlllllrl part_rlrrlllllrr

theorem part_rlrrlllll : start.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l (by decide +kernel) part_rlrrllllll part_rlrrlllllr

theorem part_rlrrllllr : start.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1dd86d39cd0e74366c2e751d99acd81cecd073a39870732add151ad8eb4360f633b327666cc1d9b1b341d9a3b3621aa6c6ce70cd9b13b1968c8ea74566a366c0
  decide +kernel

theorem part_rlrrllll : start.r.l.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l (by decide +kernel) part_rlrrlllll part_rlrrllllr

theorem part_rlrrlllrlll : start.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x732d4e65a8d6a6d1cc6b54da3984d59ab1ccb64d9c5b20d6cad51b60d9c69b2d85ad5368e70d6c9b45b3826cb3558da71b1d32d846cd56a8db0365b3626ad91b366c36ce06d8b66ac4d96cd88d6c9b506b365a359ac66cd8d60d55a6b46cd8b366c5a06ce36635b26b46d38359a6cb4d686cd8cd96c9b016d8e39369c68d9b1b361acd86cd98e1b36366c366cd835ad1b60359b31b336c70d6826b6365a6b4366cd582d6c9b50d9ac6cda26cd66c45ad935a8399a6e61a56d632738d8d5b0d66b0d6c66d4d6c0ae67334e71b06da68436c6c5b4e1ad8da2da6c1b3662d96cd89ad90d996d26b45b2d94d6c80b69c6738c6cd8d66ab0d9b360db1d0d5b329ad91b63a06ccd98db31b4731b4da39810
  decide +kernel

theorem part_rlrrlllrllrlll : start.r.l.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce3559aac366cd836c74366cd86cd9b06d8e0db1c56c9d38ad91ce366c366cd82d6ce1b61366cd86cd9b056d8ec21ccad536568d6cd86d8574e26b9c36c2ba7106cd8e9c59d38ac3669ccacd9581d38ad4e656a366cd86b9c1b63a1b354d6a3a70536566cac6d8da398d9c6c28d9a732cd961b3559aac035b386d8731b636c3986ab3558db1c57329d38ad94366c6ab54d95aa0d9aacd86b668359b1ce2d93996a26cd8d966cb11b366c35ac02
  decide +kernel

theorem part_rlrrlllrllrllrl : start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrlllrllrllrrl : start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb3658b6716c9b38b644d9ac5b2d4e65a88d9b1b2b36561b366c0d966cb45b38d8d9c730a6b3562e65a9ccb511b363566ac4d9b20d99c731b4d8d9d05b664d99b4d982733670d6c2d5b3116b4d399b638730da8d9b06b4d8e9c369b1b4e0d9b1761cab6c0e669b38d86cd8d98d9c5ad36038b666cc6e636c398d69b61ce06b35a738d81ad80
  decide +kernel

theorem part_rlrrlllrllrllrrrl : start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366cd86d60d9b1a9b363646cd9b0d9b3603ad87669b381ad6c3b335a036c71cc6cd9b0d6cd836c706cd98d9b18d9b19b36364db1b3600d66b0db1c731b6368e61b36366c366c366cd86d8366c6cd61b36366c1b366c35b3601ad8cdb19b3636c1ccf181ad35a0d9b1b29b363646cd9b0d7381b2b6535b28d9b361b366c06ccd6c35b33660d9b361b615d3366c06cd9b0d73836c74366a9b346d8da0d9b19b36364e71b3606e32b5b3601b49b63a398db1b4730d9b1b361ce366c1b366c35cc1b3636539c6cd8366cd86b980e6673346cd9b0dce0db1c366cd86b9c1b6380d66b40
  decide +kernel

theorem part_rlrrlllrllrllrrrr : start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b638b64d9b17322d9a9b346d8da1ad536a36c6d814e65a9ccb645ad3639c369b1b4e0a36566cac6d8e2b994db1c573286cd8e656a9ccad503671b1b363985ad4da8db1b435a9b45ad3609ccd8e71b0b69b1ce1d32d9c116ab3558da716c9b38b644d9b1ccb4e65a20
  decide +kernel

theorem part_rlrrlllrllrllrrr : start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_rlrrlllrllrllrrrl part_rlrrlllrllrllrrrr

theorem part_rlrrlllrllrllrr : start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_rlrrlllrllrllrrl part_rlrrlllrllrllrrr

theorem part_rlrrlllrllrllr : start.r.l.r.r.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_rlrrlllrllrllrl part_rlrrlllrllrllrr

theorem part_rlrrlllrllrll : start.r.l.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l.r.l.l (by decide +kernel) part_rlrrlllrllrlll part_rlrrlllrllrllr

theorem part_rlrrlllrllrlrl : start.r.l.r.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b363995aa732b543671acd560d9b361b58366c6cad4d958733559b06b5a36c0e656a6b66c38adb191b366c6d16d8c86b4d95aa366ac1aace6563566cd8e2e50d66ab1b35606b9c36c2ba7136c6d85732366c6cd61acd873366c36c1b3634d9c6cd8366cd86b67013a656ca74e2b651b3638b99366cd86b66c16e638836566cac6b66c3730ba7136cc7617286ab363a659d38b00d9b361b6706d8e1ad9b0db0e9c1ad35a359ac366b1acd60d9b1b3586b369a0d569b2b46ab36656c86b358d66ab06b4d66ab0d9acd802
  decide +kernel

theorem part_rlrrlllrllrlrr : start.r.l.r.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8cb99366d17388b6666cd3661ccdb1c14d56a9ccad946cd996c88e656ca732b546d8cae6535ce1b615b4e286ab3558d56a732b65036c6d17326cd8b9916cd8d3668d6cd86d835a6d1b34db029ce2d939c5b22d99b1b631b4d8db1c146cad53656a36c6d85ce26cda2e644d566ab1ce2b6539c56ca035696cd86b669b341b3368db18d969b36346cd8d9b0d9b303a761b3b336036671cc6d998366c3719b636c1b3986cd8cd9ac6cd836c66cd8db01acdb1686b3580d69aad1b35626b358d9b11b3635a6b4366c6b3581b2d365a2e65a9b38b991366ac5b365a88d9b1aad53656a1b38d66ac06b4d9968d9b16cd89ad35a3643671b316d26b4b16ad4d9c5cc8b66725366ac5a02
  decide +kernel

theorem part_rlrrlllrllrlr : start.r.l.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_rlrrlllrllrlrl part_rlrrlllrllrlrr

theorem part_rlrrlllrllrl : start.r.l.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_rlrrlllrllrll part_rlrrlllrllrlr

theorem part_rlrrlllrllrr : start.r.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b64d6a369c35b29ad46d382d966cb16ce363671b0a732d9a6cd146ce3559ab0d9b3606b3662b671b1b38d85365b336628d5cca6b641369b1b1b4d8d85b2d9ac535b235cc6d0d96b358a6b651b536823659b2c6d8da398da9d1a26ce659ccb0356ca6b51b4e1ab64da8b69b05acd98b671b1ab61366ccd88b56c9ad90d66c5ad8d5b09b2d9b116ad94d6ca09b4da398da71730b66b3626d916d3686cb66c4d5b22da9b411b2cd94da71a6d38c4d9ccce6620
  decide +kernel

theorem part_rlrrlllrllr : start.r.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_rlrrlllrllrl part_rlrrlllrllrr

theorem part_rlrrlllrll : start.r.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.l (by decide +kernel) part_rlrrlllrlll part_rlrrlllrllr

theorem part_rlrrlllrlrll : start.r.l.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad98d9b31b1b336366c343675363a6c0d5b31b0d9b0d9b19b2d364d9a1b36335b1ad1b3606d999a3665b2d936606b62d3686cd839c6cd8c6d3706cd8d9b0d99b0da7074b66c6cd8369b4399a66d31b356386d36076668eb0ecd8db0d9b1b360766c6b61ad8d6c0399a738c6d368d9366d1a1ad3668da6c7326d3639c406cd8cd366a6cc366c71b36361cc6cd8d9b0d9b0d839a6ab476668da70eb31b4c06ccd66c1ad35a8d9b1366c6cd68369b1ab35a1ad8d9b0359b2d16b3996a26b355a366ac46cd635a6cad50d9b1acd60366c66cc731ad35a364da6c6c86b59b30e6366cb51ab1b36366c1b0366c6c6d8c6cd8d9b1366c6cd836c6cd86cd981b34d998d9b19b361a6cd68d93666a03666cc0
  decide +kernel

theorem part_rlrrlllrlrlrl : start.r.l.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2cd6a35a9ad0d9ac6acd682db1acd961b36c1369b16b365a26b4d6a35a9ad05acd6365a6b50db1acd608d66b986cd5a1acd86d16cb4d6c8da6b1359ac6b35a826b365a35a9ad0d66d86cd5a0d68b666d86acd9686d6369b60710db1b3586cda16b64d686b358d69ad0dac6cd60b66d873611b35a364d9b1b360b6c6cd61b36c1366c5b3589acd68d9b116b35a35a6b436c6b35820d8d9b1b26cd46d8d86cb5ac4d6c8d69b606cd58d969ad4366cd60b65b626b643566b46d3626cd6359ad05b366ac35b086d36398d69b46ce0d9b46d85ad3686cd9ac366c2d6c9b404
  decide +kernel

theorem part_rlrrlllrlrlrr : start.r.l.r.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b358d9ac366d82d96d89ad90d59ad1ad4d686cd6366b416d366ac366c2366cd8c5b36366c36c6cd826cb64d96c8b59ad46c9b358d9ac10db1a5b34d86cd6c39b0b6c6c46ccd8d8b66c64d9b19b6366c16d8d9b0d9b082d9b26d86d386b64d9a36c6c1b2d9b1365b6239b1b26cd90d9ac6cd6a1b366c16adb135b206ce36369b1cc35a6c6cc6cd8db0b69b404
  decide +kernel

theorem part_rlrrlllrlrlr : start.r.l.r.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.l.r (by decide +kernel) part_rlrrlllrlrlrl part_rlrrlllrlrlrr

theorem part_rlrrlllrlrl : start.r.l.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.l (by decide +kernel) part_rlrrlllrlrll part_rlrrlllrlrlr

theorem part_rlrrlllrlrrlll : start.r.l.r.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad8b59ac4da5ad622d726e44d66b45b2d365a89acd62d69ab445b4b5a93696b488d969b2d45b2d936c65b226b35a2d69ab445ad4b59ab44da5ad6226cb53665b22db1b16c9b6362d913569b2d16cb4d96a22d66b45ab4d9689ab58b59ad110
  decide +kernel

theorem part_rlrrlllrlrrllr : start.r.l.r.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ad62d969b2d135ac5acd9688b96d26b69135a6b1732d365a26b365a2d969ccb6445b4b66c4da5ab5888ed1d85b26d68dad0b9916cd8d9b0d9b1b360ada6b61cd685366c6cd86cd8d9b056b366366b428732d4db1c5b22da6b46d85d8e26b4d68db0b66c6d8445acd968bc715b29b4ec2b94356b16cb4e65a889b636b42db136968b59b361ae615ad8d6c29b34ad9436c6c5b26d8d8b9916b4d9c36b0b66c6d84d66c6d85b3636c222d66c5ad2b535686cb4d968b996c9b2d9110
  decide +kernel

theorem part_rlrrlllrlrrll : start.r.l.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_rlrrlllrlrrlll part_rlrrlllrlrrllr

theorem part_rlrrlllrlrrlrlll : start.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccd396a6cc3a8dad18d9b1cc732d9c1b32d99356ce21ad3671b0d731b32d9b01acd98db1c731b4db0e60d6b98da035d86b86cd86cce4dd0c6b8d6c3b1b63b035a9ad1b36b603665b336c1b362da6b41b3b360d9e41b334d9b1b6383746b9900
  decide +kernel

theorem part_rlrrlllrlrrlrllr : start.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d358d6c6d8366c5b34d6c0d75a1aeb40d99b1b33636c6c1ab6635da0369c731b6368e61b39c39b0d9b1c371a6cd1b39c36c06b63399cd8db06b980e6575a1b38ad6b606cad8d6c715ccc1b362d69b60da6c5b3235d6c1ccad506b636c3670d9a6b46d8e0d6a6b46ce6c367381b638adac0e71b1b638d86cd3668db1b0d6a6d1ad8db0035c6b8769b41aec35c366d6c06ccbb3435d9ac0e766c1cec83999b26ccb9c69ad81ba36766c01d2d5aca6ad694738e61ad355aca366d1cc0eccad6b60d99b315b36370a3656b29ad2b666cc50d766c1b32b5ad81ad8d656cca00
  decide +kernel

theorem part_rlrrlllrlrrlrll : start.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_rlrrlllrlrrlrlll part_rlrrlllrlrrlrllr

theorem part_rlrrlllrlrrlrlr : start.r.l.r.r.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x75a6c6cd0d9c6ce1b63b0d9c0eb4d6a35a6b435a6b646b4d680e96b635b0d9b1ad81b4d8da6d0da6c6d3681d96a6b62d9b11d8e1ad4d96b48e61ab4d95aa366cb64763803d8e3a70d9b1b360ec7873873398e6d0366c6c6ccc6cd8d6c1ad35b06cd9b0d8dac6369b1ad8399cc733980366c69ce31b535b38366b4369b0763b0d9b1d0d9c6ce1b4ec36703ad9356a8d69ad0d5a6ccb646b535a01d4d9b1b0eccd4d983ad8d6c366c1b4d8da6d0d9c6ce0766c6cd86cd8d986ce639c00
  decide +kernel

theorem part_rlrrlllrlrrlrl : start.r.l.r.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_rlrrlllrlrrlrll part_rlrrlllrlrrlrlr

theorem part_rlrrlllrlrrlrr : start.r.l.r.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8b4d9c6e1b351b4d74366b8369b03b2747669a6c3b35a34d980d6c5a6e83719cc6cb536706d46b36668c6b62d761ce1b360d99b89d3a1870
  decide +kernel

theorem part_rlrrlllrlrrlr : start.r.l.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_rlrrlllrlrrlrl part_rlrrlllrlrrlrr

theorem part_rlrrlllrlrrl : start.r.l.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_rlrrlllrlrrll part_rlrrlllrlrrlr

theorem part_rlrrlllrlrrrll : start.r.l.r.r.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd963656a732b54369b1ab355a0d9b1b4d86cd66c0d569b2b4732d4d9c5b226b35636569b2b506cd8d66ac366cd80d9c5b26d8d8b645b6368b6713666c5b636226cad53995b28d9c5b26cd8b9911aad36568e715b29b4e2b650d9ac6cad4d95aa06cd8b99366c5ce23666c6d8d86d362d69b604e65a9b38b646cd8e6369b1b38234d95a9ccad46d38b64d9b16c89ab3558e656a9ccad500d66c6cd86cd9b06d8da1b36359aac366c6cd8366cd86d81aad355a365a9ccb644d9ac6ab4d95a8366c6acd561b36366c0d96732d16ce2d9366c5cc89ab355a365a732d446cd8d569b2b4366c6cd600d9b0
  decide +kernel

theorem part_rlrrlllrlrrrlrl : start.r.l.r.r.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd98
  decide +kernel

theorem part_rlrrlllrlrrrlrrl : start.r.l.r.r.l.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2d3996a2d96c9b362e644d969aad46cb4e65a88d66ac6ab53656a86cd8d66ad036716c9b362e646cd8e6365b3831b2d3996a3665b26ab9906c6b365a2d969b38b644d66ac6acd968835a6b6619b4d6cc31ab4d996c8da61ce1b2d4d9c5b23596a6cd8b664359b2d1acd996a0d86ccd8d96ce0d5a6b6435cc746d35683666cd839c3671b1b363985b363670d96cd831b2d36716c8d9c6c6cd8d9846c0
  decide +kernel

theorem part_rlrrlllrlrrrlrrr : start.r.l.r.r.l.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce2d9366c5b388d9b1cc6cb66c18d96c9b362d91b32d9366c5b38839c365a6ce2d916ce2d9366c5cc89aad3656a365a9b38b6443671b1b36366c1b2d9b0d56c86b36668d9c731b2d9b01b336687386ce2d9366c5b2366c6cc6cd8d9b04d969b32d46ce2d9366c5b20d8399a6cb6706e35b21b634d9ae606cd366c1b361b33671b0d9c6cc6cd8db1b03a66b6635b03666cc366c1b2d9c35a8d7686cd8399a6cd8d986b6635b20d9b1b360d9b0d9c6c6cd8d9c1b2db1b0d9b16c86b36668d9b1cc6cd8d9b01b3366c1b3680
  decide +kernel

theorem part_rlrrlllrlrrrlrr : start.r.l.r.r.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_rlrrlllrlrrrlrrl part_rlrrlllrlrrrlrrr

theorem part_rlrrlllrlrrrlr : start.r.l.r.r.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_rlrrlllrlrrrlrl part_rlrrlllrlrrrlrr

theorem part_rlrrlllrlrrrl : start.r.l.r.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_rlrrlllrlrrrll part_rlrrlllrlrrrlr

theorem part_rlrrlllrlrrrrl : start.r.l.r.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36355a6cad4366c6cd60dc6d36c1b359b0359ab1b2b53995aa1b363566ab41b36366c366cd80d95aa6ce2b651ab4d9973226b5355aa35a6ab541b2d355a355aa732b650d9b1ad4d56a06ce2d936717322d9b45b389b362db1b113656a9ccad946ccb5366c5cc88d95a9b2b51b4e2b65369c573286b3563656a9ccad500db1b361b366c1b6361b36366c369b360d6d86d81acd635a6b4366c6cd68369b1ab358736366c0d569aad1ab3996a26cd6366ac46cd8d59aad0d9b1b3600d68
  decide +kernel

theorem part_rlrrlllrlrrrrr : start.r.l.r.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb4d96c8b569b32d91359b2d45b365a88d56a6cad51b2b653995b286b3563569b2b540d996c9b362e646ce398d5b3609b2d93665b2365b26ad9906c6cb4e65a8b6716c9b362e644d569b2b51b2d4d996c88366c5ad86c6ad3665b2359a4d9ab46cd60d86b4d6cc366b4359b0d9b30d8d9c731b36366c16ccd98d96cd826ccb64d9b1732366cd86b6611b035a6ab46cd626cd8d9b11b363566b4366c6cd81ab365a8b65a9b32d91366ac5b365a88d9ac6acd9689b36359ab01b363366c6cd836366c5b3626b4d68d9b10d66c5b26cd6a351b1ab3665b2359b32d90d9ab1b3560d035b0
  decide +kernel

theorem part_rlrrlllrlrrrr : start.r.l.r.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_rlrrlllrlrrrrl part_rlrrlllrlrrrrr

theorem part_rlrrlllrlrrr : start.r.l.r.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r.r (by decide +kernel) part_rlrrlllrlrrrl part_rlrrlllrlrrrr

theorem part_rlrrlllrlrr : start.r.l.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r.r (by decide +kernel) part_rlrrlllrlrrl part_rlrrlllrlrrr

theorem part_rlrrlllrlr : start.r.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l.r (by decide +kernel) part_rlrrlllrlrl part_rlrrlllrlrr

theorem part_rlrrlllrl : start.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.l (by decide +kernel) part_rlrrlllrll part_rlrrlllrlr

theorem part_rlrrlllrrll : start.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab365a8d9b8cb50d9b1b360d9b3561b58365a9b2d46e636c2e64dcc6d17321acd58d5a9ccb641b3659b28db0366c6cd58cd986ccd35966b4366c66cd8e6c0b66c6ccd913667316ac8db196a6e63a2e646cccd98d6c626cd58d640
  decide +kernel

theorem part_rlrrlllrrlrl : start.r.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b363359b1b360d9ac6c6cd83669b3350d95aa4b69b1b1b361b336346cd2d9464d69ad1b3626b4d68d91ad35a359ac359ad1b3581ab3665cc8b5694d9ab16cd88d56a9ccad946b36656a1ad3568d66b01d68eb343b1d9b01b35a358d9b0d99b1b360d9b16cd89b32d91acd635a6b4366c6cd603669acd61b3353599acd805ad35a359ac366c6d3683669b361b3660d66ab1acd95a86cd8d66b06b366ac35b360366c6cc6cd86cd8d8d9b06cd58cd9b1b360d9ab1b361b36366c0359b19acd69b0d9b341b4cdac706cd8d4d9b1b360d9b1b1ad808
  decide +kernel

theorem part_rlrrlllrrlrr : start.r.l.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd9b0d6ce0b731d1366cd61ae705b6388d9b1b361b36361b36366c359b06cd58cd9b1b360d9b1b361ce366c04da717326d38b991b3632db19366c6cd86cd85ad9b0db083996732c738d9b0d6c2dac71366cd86d9c16d8e886ab54e65a9b4e2e50366b361ae705b6389b366c35ce0b69c46ab4d95a8d99b1359ac6cd58366c6acd96a1b366c0d966cb16ce398d97309b38b99a6d846cd8d969b2c366acd6026d38b64db1c5b2366c6cd86cd9b06b66c36c1b2d9a4d9b235b386d811b2cd9635ab361b985d389ad9c36c2e64355a74e2d4e6580
  decide +kernel

theorem part_rlrrlllrrlr : start.r.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_rlrrlllrrlrl part_rlrrlllrrlrr

theorem part_rlrrlllrrl : start.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_rlrrlllrrll part_rlrrlllrrlr

theorem part_rlrrlllrrrl : start.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d9a64d99ad360b64d9aad918d996a6b4d8b6646cd366c626cd5a8d9ab0371b361b3616cd8d89b3634d9b360b66cd86d845b34b6664d9b16cd8cdb1889acb5366c6d85b3622db349b666446b64da369c35b26b46d382d969b1ad361b633662d5b89ad904d996c9b4e2d91b3365a6c366d3820d9ab36333666cd26c50
  decide +kernel

theorem part_rlrrlllrrrrl : start.r.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d362d68d6cd837991d363b363366073ac8ec9d66c06d998dd906b61b36335a6b46cd8369b16b6c8d68d9b03666b8d86cd8b5c786cd80d6969ab4359ac0
  decide +kernel

theorem part_rlrrlllrrrrrl : start.r.l.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b358d9b0d9b1b360b5a6ab51b3626b35a366c4365a9ccb646cd6c26b365a8d9ad416cb53996c8b56a6cd8b991366ac5b365a883c5b363366c626b4b8b99b16d26b2c4366c5b3626ad91b363664d9b1b3606cd58d9b0d9b1b360b6c5b3626cd8e6c41b33662d9b1a4d9b36316cd8cd9b1b082d66b1ad35a1b36359ad06cd8d66b0d9b3606acd568d5a9ccb51366c6b4d568366c6b3561b366c06cd8b66c4d69ad1b235a6b46b4d686b35a35a6b40d5a6ccb9916cce629b3568b66ac46ab54e656ca3566ccb5135a6ab46cd5881b36366c366cc35ce1b0d9b1b361b366c1ad9b0db0366b46c9b31b36369b0d9b06cd8b66c4db16cc8d9b1ad35a1b36366b004
  decide +kernel
