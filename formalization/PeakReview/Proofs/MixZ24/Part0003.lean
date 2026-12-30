module

public import PeakReview.Proofs.MixZ24.Part0002

/-! Mixed root zero, proposed leaf ranks 22064110 through 22085811. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrlrllrrrrrllrlll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e8b3b61bb074f341d35cc3835b19d1b36336c1b8e9706b8ec6743ad86e06cd8cd6c366c66b60d9b19b61b36336c0d9b19b61b36336c1d8ce8d6c66d803d1ba1ba873cc31d8d9b0d6c66cd83d874d9b03ad874b5b073d806ae64e8d716cd8c790d6a6d1ab993681b36366c367386cd835b1b61b398d6c0e9b1cd1b6363a6c1cd8e6c3a6c73600d6cc6cce7073b074db30c6db1b0eb1b3383b361d9b03b361cd9b06d98d9cd80766c3a6b0eb61d9b03ad8766c1d36cc0ea6b9866b4d68db0d69b46d8366b1c6b35a381ba8cd9b471ad368e86cd8d70d9b1c00
  decide +kernel

theorem part_llrrlrllrrrrrllrllrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1af47b071ba88e971d8b875b0ecd81d9b0d70db1ae6c06cd8cdb0d9b16d836c5d1b362ec0d6c6761b36336c1d366c3b17403a6e619a766c3a66d83d1ec0f61d6c1ba81b38b8e65c359cb0ec5c6b8b8766c360d9c5b61ccb6c1b38bb0e65d81b362db0d9c5b60d6c5d1b38ba00
  decide +kernel

theorem part_llrrlrllrrrrrllrllrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1db0dd83a6e60f1ec1c35b1b361b363366b06d6c3b1b36074d9b0ec66cd83d1d6c0356c9ad1ccb6713686b4da35a9ad0366c6cd86ce70d9b06cd8d6c366e1b36074d8e68db1b1d8d839b361ce61d366c3a6cd803a5ad86b63366c1db0e9b3606e8e99b60f47b01ccb6c68e65b63435cc6ce1b39c366c0d6c66cd86cd8ce9cc1d366c35b1b3601ad35a357326b435a6b46b4d681b3639b1b0dc6c6db0dc0e9a6c6d8d8e9a1d34e636c6c74d00
  decide +kernel

theorem part_llrrlrllrrrrrllrllr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrrlrllrrrrrllrllrl part_llrrlrllrrrrrllrllrr

theorem part_llrrlrllrrrrrllrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.l (by decide +kernel) part_llrrlrllrrrrrllrlll part_llrrlrllrrrrrllrllr

theorem part_llrrlrllrrrrrllrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x775163ad86c7635b06d98d9cc3741b8b8d9c5c3b361cb835c762e1d6c3603d167a3743760de861b4b724d696b486b636c366c6b60e9c763a0dc6c7363706cd8d9b0d9ce1b3600d66b636730dd0e9d861d8d9b0e37463b361d361ec3b36075b0ecd83a6d8037619a766c3b360ec6b9a0dac6cd61ba075b0dc3a6d83a6b6870dd866ce38d9c70d9b46ce30766c3a66d83d8766c01d4d7635b438dd180
  decide +kernel

theorem part_llrrlrllrrrrrllrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llrrlrllrrrrrllrll part_llrrlrllrrrrrllrlr

theorem part_llrrlrllrrrrrllrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad73d60cf11bd0cd3d16b63b0d9ac6b60e9ae606f31d3a1e806f21ceec4c60
  decide +kernel

theorem part_llrrlrllrrrrrllr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrrlrllrrrrrllrl part_llrrlrllrrrrrllrr

theorem part_llrrlrllrrrrrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrrlrllrrrrrlll part_llrrlrllrrrrrllr

theorem part_llrrlrllrrrrrlrlllll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8cdb1b38366c66b6366c0d6c5b3586cd8cda730366c66cd9c1b3636399b381d2d9b0d6c66cd80d9c66cd8e61b33366c7381ccb66c636719b36341b363366c6cd8366c66cd8d9b0366c66b63986cd8cd9b1cc03996b46b51b36335a357321b2d8d68e65ad1ad40da6c74d39a1cd368e6c7341ccd6c6c359ab439a6d1ad8d4d9a0366c6c6ce61b3636361b36336c730d9b19b3606cd8d9c399b38366c7386cd8366c67339c1b3636366c06ccce71b0d999b0d9b19b36361b36336718366c69b3636706ce336686cd8cd9b1b38366c69b3639806b4d68d9b0d69ad1b4d68366c6d368d9ac06cd98d66cd0d6c6d1acda680
  decide +kernel

theorem part_llrrlrllrrrrrlrllllr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3336730e59b0d9b19ad8d9b06cd8d3673036667339c1b33366c1b3634e66cd8366c6cc7339c036738d86cd61ab66c6cd8359ce3606b66c6cd835b343659b36366c1cb366c6ce00da6d1ad35a1b58da8d69ad06d36369d0da6d1b4da0359b346b369a1ad8da359b4d0359b1ad1b3634d8d9c66c1cb36366366c726cd86cd8d360734e4d5b1ad0d6c6c72cd9b0d66c06cd369c369b1ad36836731b34da6c06d368e66b40
  decide +kernel

theorem part_llrrlrllrrrrrlrllll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llrrlrllrrrrrlrlllll part_llrrlrllrrrrrlrllllr

theorem part_llrrlrllrrrrrlrlllrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x738da6d0e6d1ae0e71ce0d6c6b61acd9a367306b563566ad43696b560738e9b439b46b80
  decide +kernel

theorem part_llrrlrllrrrrrlrlllrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1acd6366c66ce30e669ce36360d999b331b363366c686cd8d8d9b1b361b360366c6ad1acd39c6c6c1b36356b0d9a6c6cd8e70d980d9ab5873359ad06cd8d9ab580d66ccce646b51acd366c66ccc356cd06b35a36a3671ab46b6606ce366d0d99b380e65b3631b46cd8e63671b0d9b1cc6cd8d81b363366c636c8d9b1b361b3639c1b36366c366c6ce01ab664da366c6c738d1b3636366c60d996ccc6d91b363670d9b1b0d9b1b386cd8d806acd68d96c6b4359b1ab35a06cd8ce718e65b30d9a6cd8cd8366c6c6cd8c6cd8cd9b186cd3635b1b1b30395a9b2d91b339c66c1b33399366c6738c36669b3634d980d9b1b361b34d9b00
  decide +kernel

theorem part_llrrlrllrrrrrlrlllr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrrlrllrrrrrlrlllrl part_llrrlrllrrrrrlrlllrr

theorem part_llrrlrllrrrrrlrlll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrrlrllrrrrrlrllll part_llrrlrllrrrrrlrlllr

theorem part_llrrlrllrrrrrlrllrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1bb0e99ad836e836e87a0db16cd86cd8cd9ac1d35b0e5b3606b5b0d6c66cd83d1b5b00d96ce26d1b38b66c63b21ad9368d96ce26d0365a9cccd46cd8d6c366c6cd81d34e68da6c74d0e6673274cce66035b1cc6d86cd8d8da1b6c3b1a6d074d9c3a3b1cc70dd1ce06cd8d8d9b0d9b19b360d9b16cd86ce3366c0d9b1cc6cd86cd8e635b074b66c366c69ad806d35a365b388d69ad1b38b66c60d9ad1ad91b4d68d96ce206ad356a3666b6360d99cd361ab5395a80
  decide +kernel

theorem part_llrrlrllrrrrrlrllrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b363670d6c366c6ce1b435b1b1ad86cd8d9c36c0e9b386d1ad8d9c3686e8e9b361b40d999b36706cccd9b06cd8cd9ac366c6c6cd606cd8e4d9b0d9b1a6cd8366c6c6cd86cd8d9c366c03669ad1b3633686ce358d5b30d9b19ccd81b4da36716d0d6c6b61b36335a03569ab51b3366c6c1b4d369b4365a9ccb640d9b1cc71b363631b36398db0d9b1b186b636638db1cc635b1b38746d8e6381b33363598d9b1a6cd86cd8d360d9c69b1cb31b363670d9b0d9b1cc6c06b4d68d69ad0d5ac6b46ad635a0da6c6b4da1b4da35a6b406b58d6c35b1ab5680
  decide +kernel

theorem part_llrrlrllrrrrrlrllrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrrlrllrrrrrlrllrll part_llrrlrllrrrrrlrllrlr

theorem part_llrrlrllrrrrrlrllrrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b362d9b0d9b19cd836d872d9b03a5ad86cd8cd9b06e36d80e65ad8c6ce335b186ad98d96cc1b3633a6c366c66d8d8396cd86e2e680d6a6b46cb9c4d686b4da35b26b40d9b1ccd86cd8d9b0734d8db1a730e69b1d34e680d9c66c733361b38b63999b06cd8d8d6c366c66c36c66b61b36336c07333663666c365b8c6ccd98366c66cd1ce3361b38b9a39c67301b3358d9ac6ad8366b1b38d606b66366cc366cc6b36680
  decide +kernel

theorem part_llrrlrllrrrrrlrllrrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b363639b0d9b1a6c366c673986cd8d8e6c0d9b1b386cd86cd8e70d86cd8d366c366c731b36036666cd86cccd86cd8cd9b1b0d9b19b306ce3366c36666c366c66d8e706cd8d8d9b00d69ad1b361ad35a369ad0738e6369b46d35a035b31b3661b366359b340d9b1a6c6ccc6cd8cd8e71986cd8d8ce71a6366c6c6c6cd8d306b34d4d9c66c6ccd0d999b1b31b3634d8d9b19b01acd6635a69ad35a0d9b1b336981cda369b40
  decide +kernel

theorem part_llrrlrllrrrrrlrllrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrrlrllrrrrrlrllrrl part_llrrlrllrrrrrlrllrrr

theorem part_llrrlrllrrrrrlrllr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrrlrllrrrrrlrllrl part_llrrlrllrrrrrlrllrr

theorem part_llrrlrllrrrrrlrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llrrlrllrrrrrlrlll part_llrrlrllrrrrrlrllr

theorem part_llrrlrllrrrrrlrlrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d9b0db360e9cce7074e67380d731ad86b670d9b380dada1b61b6366c6cd8369b3635b01b63b0e9ad6c1cd6b600ec71cd9b0db3606ccd9cc6cd81e38db3361b583c71b5b0db00e9b39c1d367381e8eb66076635b3437506b66366c6ce60d6cc6cd8d9b03a9b3635b0766366c6b603a6ce35b074d9c6b6075b30e9b3635b0074d9ce0e9b360e9b36707636730366cd86cd986b6635b3035cc6cd8d6c1ad8d9b1b06b66366c6b60d9b31b3635b01b4d9c6d83a6ccda0ec6cd8db06b6366c6d800
  decide +kernel

theorem part_llrrlrllrrrrrlrlrlrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3a3d0d3a6ce7074d9ce074d9cd0e9b39a06b6635cc3ac6b660366c6cd86cd86cd8d9b0d6c1ad8d8d9b0d9b1b361ad81ad8d9b0d6c366c6cd86d835d876366c36c0738e70d9b0e71ce1b360e71ce1b361ce39c366c0e9b361cdb074d9b0e9b360369b1b361b3661b36366c367306cd8d9b0d9b360d9b1b361b36600e9d1d8ec1b1b66c3ad83a6ce61d366c0d6c6d1ad98d7301b36366c368d9b1b3618d9b1b361ad86cd8d9c36c0d9b1b361b61b363670e1ad8d9b0db0d9b1ce1b60371b86cd86cd8d9b06e370d9b0d9b1b3606cd8e7361b06cd8d9b0db0d9b1b361c366c6cd86ce61b36366c36c00
  decide +kernel

theorem part_llrrlrllrrrrrlrlrlrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ba70d8e6766c3b06b69c0d69b46ce1b363670d9b0d9b1b386d06b368d9c35b1b31ad86b636636c06b4d8e71b1b361b363670371c736c370366d86ce1b3636636730d9c6cc6d803699b9c36c1b363666cc71b4c3669ace4e3698366b9361ad986ce35a71b300
  decide +kernel

theorem part_llrrlrllrrrrrlrlrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrrlrllrrrrrlrlrlrl part_llrrlrllrrrrrlrlrlrr

theorem part_llrrlrllrrrrrlrlrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l (by decide +kernel) part_llrrlrllrrrrrlrlrll part_llrrlrllrrrrrlrlrlr

theorem part_llrrlrllrrrrrlrlrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b366366c35b31b3660da6d1d3b039b3361b961b6366c6d836c6cd8d81b33c70d9ce0d99b8d86ccdc6c0366c6c6cd8d9b06d336c6d06d8e369b3631ce660d9b1b1b3670d9cc03ac6b661e87274d9b1b60ec6cd8e83ad86f1d03578d1b366c1d35cd01b3635b0ec6b60e9d1e836c6cd8e86d8e71874e71d0e9b381b366c366ce0d7361b39b00366ce3670e9c6ce06e3d06d68d9b1b38d9c0e5d3a079738634d6ce3670e5ce06e8c0
  decide +kernel

theorem part_llrrlrllrrrrrlrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r (by decide +kernel) part_llrrlrllrrrrrlrlrl part_llrrlrllrrrrrlrlrr

theorem part_llrrlrllrrrrrlrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrrlrllrrrrrlrll part_llrrlrllrrrrrlrlr

theorem part_llrrlrllrrrrrlrrllll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ec3a66b60f475b03d1ba1ba835b16cd61b36336c6cd81d366c35cc6cd81cb5b0d6c66cd83ad874d9b00d96ce26b51b32d9b18d7321ad935a35cc9ad039b361cd87366c39b3606cd8d9b0d9ce1b39c06d8d3668db1b1b6360e9b1cd1d363a6c035b19b361b363366ce074d9b0e96cd81d335b0d6c69b360f61bb01b363366c738366c66cd8d9b0399ce1b361b362d6c6c0d9b19b4d9b06cd8cdb1b3606b98d9b0d6c66cd6806cb67135a36716cd8c6ae64356c9ad1b2d9b18d6a0734da3a6c73439b1b473639b036c6a7346b6358db1a1b4d39a36c6b1b63600
  decide +kernel

theorem part_llrrlrllrrrrrlrrlllr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8b99b360d9b19b6366c0ec5b361b363366ce035a5b361b363366cd81b5b0ec66cd80d6cd8d9b06b66c6cd81b32d6c6c3665b3636701ad6c6cd835b36366c0d574d86ccb6c6cd803665b3631ad91b38b66c6356ce21b2d9b135a8d5b3626b5039a6d1b6363668734da3a6c7341b38d6c6d835a732d90e69cd1ad8d6369a80d996cd8d9b06cccd9b1b3606cd8cdb1b360d9b19ad8d9b01b3339b1b360d999ccd9b0366c66cd986cd8d3666cd806b66c6cd835b36366c0e56cd8d9c1ab66c6cd80d6cd8d9b06b66c6cd81b32d9b1b360d996cd8d9b006d368d96cd88da6d86ce3366c60e9b46cb9c474da365b36301b4d8e69b4369b4734da0e66d8e1acd968734da36c6c9cd00
  decide +kernel

theorem part_llrrlrllrrrrrlrrlll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llrrlrllrrrrrlrrllll part_llrrlrllrrrrrlrrlllr

theorem part_llrrlrllrrrrrlrrllrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd98d9cc366c736361b38d6c6d0356a6b2d46cb536666c86b3568e356a6cad40d6c6b61b366367306b56359ab50da66b56036c746d8db0738e7074d9b0e6e0e9b361d366c0d9cc6cd86ce6367301b33354d999c6ccc39999b331b38ce399983996c9b38ce646b586cccce65366c671b38cc0733a70d9cc366c7366c36c1b638d9cc6d80d5a9acd46ab53599a86b3568e356a6cb3500
  decide +kernel

theorem part_llrrlrllrrrrrlrrllrrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b370e639c7386cd83a66b63435cc6cd86ce70d9b073a730366c6c738dc39c1b363366c61ce363639c7386cd835b19b36340da66d31d2e983996cd8c6ce3366c686cd8e6365ae306cd8b6c6c366c66b639835cc6cd86cba681b2d9b18e65b3630d9b1a6b660e65b36346cd8cd9b1b0738dc398d96ce301ad368d6a6b435a71ad3680
  decide +kernel

theorem part_llrrlrllrrrrrlrrllrrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccb66c6ce0d996cd8d9b03996cd8d86cd8cd9b1b036719ad8d9b06cccd9b1b3606cd8b6c6c366c66b636700d6cd8e61ad9b1b3606cb66c63665b363606b66c6cd835b36366c0d996cd8d1b32d9b1b00d97389ad1b2d9b135a86ad935a365b3626b40e572c6cb67186cd8d9b0dc6c366c6cd86cd8d9b01b32d998d996cd8c366c6cd86cd8d9b06cd8d9b0d9b1b3601ad8d68d9b1b361ce361b36366c366c6cd80d6c6b51b36366c366c738366c6cd86cd8d9b00738d970da6d1b2da0d9ac74e8d9700
  decide +kernel

theorem part_llrrlrllrrrrrlrrllrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrrlrllrrrrrlrrllrrl part_llrrlrllrrrrrlrrllrrr

theorem part_llrrlrllrrrrrlrrllr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_llrrlrllrrrrrlrrllrl part_llrrlrllrrrrrlrrllrr

theorem part_llrrlrllrrrrrlrrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l (by decide +kernel) part_llrrlrllrrrrrlrrlll part_llrrlrllrrrrrlrrllr

theorem part_llrrlrllrrrrrlrrlrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ba6b98668dc74ce1ec37076c370e9b606cd8cdb0d9b19b60e971ad8ce83a6746b633686e36700e999a75b0e96cd837b03d1ba1e81ae64e36b62635a9c6ae64f01b36366c366c6cd835b1b61ad8d6c0e9b1cd1d3639b06b633698d9b19b6300
  decide +kernel

theorem part_llrrlrllrrrrrlrrlrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x737437437618e96cd86b62d9cc1ec3a6cd81ba35ad837b00d96ce2767072d9b18eb606b64db0d96ce31d9c0366b1b361b35a366b06cd8d9b0d9b1b3606d3639b0db1b1b4d83a667331d333a6603a5ad86b6398d6c1ba35ad81ba39c760dba06ccb99b360d9c673366c0e96cd86cd8cd9ac0e96cd86cd8d366c1b5b0e96cd806cd8cd9b18d5cc8d9b19b3631b2d9b183996cd8c6b646cd8cd9b18d5cc81ccb64e66732366c6cd86cd8d9b03669b46d8d8d9a1cccd93a6673300
  decide +kernel

theorem part_llrrlrllrrrrrlrrlrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.l (by decide +kernel) part_llrrlrllrrrrrlrrlrll part_llrrlrllrrrrrlrrlrlr

theorem part_llrrlrllrrrrrlrrlrrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cdd0f0f44e9b361d2d9b073ad81ec3760e76035a9c72d64e1ad38d6a740d9b1b361b398d9b06b636c366c6b6073639a3a6c7360e6cd86dc1cd9b0e6cd8036d874b5b073706e8dd0dd81ae2d9b0d9b174d83a731cb66c0e96cd86b63366c1ec36b601ad4da357326d0d69b46b53681b3639b1b0d9b1b361b36366c0e69b46d363a68734da3a6c73600
  decide +kernel

theorem part_llrrlrllrrrrrlrrlrrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8b66c366c66ce60eb61ad6c0dd876335b07a3740d9b19b63986cd8cd6c6ce06ce6366c36716d8d81ad8cd9ac366c674d9b03a6cd8762d9b00d5cc9b46cb66c6366a1ad9368d5cc9b40e69b473639a1b63639b1b606cd39a36c6c6d343669cd1b6363a6c0366c674d9b06cd8d8e6ce06b62d9b0d9b19b3606cd8cd9cc366c6c6ce60d6b61ad8cd9b01b32d9b1b3836666cd8e60d9c5ad8d86cd8cd9b1b036719ad8d9b06ce335b1b3606cd8ce9cc366c66d8d9c01ccb68d6c8d9b19b46ae64365b46b46ce2da35b206d3639a6c369b1cd360da6c6cd3686d363669cd00
  decide +kernel

theorem part_llrrlrllrrrrrlrrlrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_llrrlrllrrrrrlrrlrrl part_llrrlrllrrrrrlrrlrrr

theorem part_llrrlrllrrrrrlrrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrrlrllrrrrrlrrlrl part_llrrlrllrrrrrlrrlrr

theorem part_llrrlrllrrrrrlrrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l (by decide +kernel) part_llrrlrllrrrrrlrrll part_llrrlrllrrrrrlrrlr

theorem part_llrrlrllrrrrrlrrrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7cc3ae60e7b037470db5b3074d6b981d5d83a6ccd9b301f43e83d1f403b39c1b67381d9ce0dcce701e635cc3a9ad981cd6b60dad6c0e9b38d9b3074d9b1b3980dda1b6d076b60e6b5b00357b0ecd9c0de0de861e8eb983d0f513a6cd8d6c1d9366c6cd981d73439ad8ec075cd0dacec0dea00
  decide +kernel

theorem part_llrrlrllrrrrrlrrrlrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1af47cc1e87a23d86bb06f06f431ad8d8d9b30d9b1b361b366c0dd874cd6c0d761d8e35b307a37403d1675ce0e6ce703d1d7340e9e61e81d8e366cc366c6cd86cd9837474b5b03761d35b0d6c1b740da6c6cd8738e70d9b0762d9b1b076366cc3b1b360e9b39874d9cc06cd8d98d9b360da6c6cd86cd9b03a5ad86b636366cc00
  decide +kernel

theorem part_llrrlrllrrrrrlrrrlrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccced875b07cc3ae6074e8dd03599b36686cd8d3673074cd6cc366c6c9b3660735b0e66b60dd1b5b01b3634d9b1a366c69ce363660db1b35874d9ac1d8d9b360ec6cd9c03659ccdc6c1b33366ce06b634d9b360d9b1a6cd9b00399d3a1c7638db3986d9cc0e674db01b3634d9b0d9b1a6b60d9b1b386ce61b363670d9b03666b61b335b07636635b0d6c6cc6b60366c69b334738dc366c39c7386cd81cd9b0db60ec6cd61d366b01b3336730d69b398366c6cc6cd9c1b36366366cc00
  decide +kernel

theorem part_llrrlrllrrrrrlrrrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrrlrllrrrrrlrrrlrl part_llrrlrllrrrrrlrrrlrr

theorem part_llrrlrllrrrrrlrrrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l (by decide +kernel) part_llrrlrllrrrrrlrrrll part_llrrlrllrrrrrlrrrlr

theorem part_llrrlrllrrrrrlrrrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74ecc334eec1d35b607a3ae60798d5e360dd035b31b3661d4d6cc1d3a31d3666d83a6ccdb03a6b63b074d9b1b6036678d86ccf1b06b9a359e3600fa2c7a2bd87a741b874f30c0f9266e5ce1ae90d1e90
  decide +kernel

theorem part_llrrlrllrrrrrlrrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrrlrllrrrrrlrrrl part_llrrlrllrrrrrlrrrr

theorem part_llrrlrllrrrrrlrr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrrlrllrrrrrlrrl part_llrrlrllrrrrrlrrr

theorem part_llrrlrllrrrrrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrrlrllrrrrrlrl part_llrrlrllrrrrrlrr

theorem part_llrrlrllrrrrrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_llrrlrllrrrrrll part_llrrlrllrrrrrlr

theorem part_llrrlrllrrrrrrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ec974cf4a740fa435e386768da35db0cecd87a06e9798e80e873a6cd8716d9b0c9b3366c3339b361907a36e319ec4b936cd896d6c480
  decide +kernel

theorem part_llrrlrllrrrrrrlrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36335b1c6d0e8da66d33874366b1c6cd8db0d9b0746cd8cd9b1b1ad83a0e9d1d3a0d96cd8b61b4d8e636c6c7306b62d9b16c39b1b1b363701b2d9b16366c6c6d8c6cd63636c60d9b16ce70b61ad8d9b0d98d9b1b361b3601b4d6a366b506cd638d66ce470d96cc71cb66380e67331d1ad68e86b6335b1c6d0ec8d96cce1e41d38e9d06cb66c670dc6c736360e5b6331b34d9b0366c5b36336c1b4db0d8da6b61cd81b4b66c66c39b1b1cda3700d6b1cb6586b58d96cb0395b367071b38ba6cd8386b58e35b34700
  decide +kernel

theorem part_llrrlrllrrrrrrlrlr : start.l.l.r.r.l.r.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b338da6cd83a366c679366c1d0da66ccd8746ccd9b30e83a74753a0e5b62c6b3666359b3306b6536666cd8d1cb366c681b2d9b170dc6c738d8396b62c6cd4dc6b01ad4d6b0d6a6b506b368bb386cd6838d9b1766c35b07436666cd9c1c6cd8bc9acd8380d6c5d8d9b0746b743a1cad9b383a3597366c1c1cba706d4d71a6b63986b8d366c6cc0ea6d98eb839b31d366c035b4b1b3666366ccc1b94d66b8c6b3671a035ac6b5a1ad635ac0d6c5d6c3a1d46b93c86cd8bb386cd838d9b175b0d6c1d00
  decide +kernel

theorem part_llrrlrllrrrrrrlrl : start.l.l.r.r.l.r.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrrlrllrrrrrrlrll part_llrrlrllrrrrrrlrlr

theorem part_llrrlrllrrrrrrlrrll : start.l.l.r.r.l.r.l.l.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b7938f631d063ae4e673839b435d8c7339b06b98d9ce01b5cc6d1ad98d7301ed19db0f06e8f072e6371c1d9ac363b358735b039c7383b471da3b0738dc03c9d3ac6758eb6039d2e9d035b273368d9d39074e9c74ece000
  decide +kernel
