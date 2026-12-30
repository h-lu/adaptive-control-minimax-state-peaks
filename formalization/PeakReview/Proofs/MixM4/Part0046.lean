module

public import PeakReview.Proofs.MixM4.Part0045

/-! Mixed root 4, leaves 903230 through 923198 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrllrlrlrrrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b368d9b0d9b360db2d1b398d6c0d66b473365b606b4d68d99b506cb66c4d7388d356cd326b5b190ecd1b19cd98d80d9b31b6686cd8e1b368d9b0ec6e3606b59b1c3b235b61d9835b49b2d8d68d9a46d8d8d359ad1ae4d681b4d6c8d9b4db0d00
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b64d9ac6c8d66d1c9b35b1ad0369b2d46cda6836ccd87666cc1ccd39c721b1b4b5a731366c5b336639c21b66b0da6c36369acd86c0d6b4d68d86d6b186ccd6c8d6acd68d81ccb5a6cd19366c5b632366c5acd9a3626cd365b0da643656b4d6c29ab5b14732d66cc6936c6c5b6320366e6361b59b341d99cc3b41b339b4db036cd35a06b6c4d9b172d8e708db361b1a74e363671cc371b10da6b6c46cdce1b1a0764ced31d0e66c732d86cd589ad6367174c6b9c41ad98da71b1b362da7036b9981ccd8b569b384d69b346cdc2366c73361ad939686b63a71b1b38ba7000
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrrllrrl part_llrlrrrlrrlrrllrlrlrrrrrllrrr

theorem part_llrlrrrlrrlrrllrlrlrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrrllrl part_llrlrrrlrrlrrllrlrlrrrrrllrr

theorem part_llrlrrrlrrlrrllrlrlrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrrlll part_llrlrrrlrrlrrllrlrlrrrrrllr

theorem part_llrlrrrlrrlrrllrlrlrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d3a3b2635a6d1b4e8366b46cd835a9ad1ad935a1ad4d68d6a6cb41b35b0d9b03a9c6d63a1b361ad368d69d90d69ad1b2d368366c6cd80dc9c36d271d8c6d3a3a706d366c366cd81d386b69365a35b1b26d69ad035b26cb91b4d9a0d9b1ad35686d366b036c741d33a9c36cd86d8335a6d91b5a6b43c1b2d35a39a6da06cd9b0d9b36074e039c731b38e61b2d9ad0e5b3606b98d69b46d386b4da369d901b2d935b235b26e435a6b46b64d6c81cc6ce398d9c738366cd86cd8366b46cda1b36366c1b4d9b0d9b3603a71d4e1b670db06cb4da369d835a6b46b4db20d9b361b3680dd4e1e40
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrrll part_llrlrrrlrrlrrllrlrlrrrrrlr

theorem part_llrlrrrlrrlrrllrlrlrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8e39c3cce66733670366cdc80db361b1b36cd81b36361b639c6e0ec7980de8e3c61b366c6d86f2370d80eb1d9b61b06d8e39c3b366c366c06ba6e8e3980d9b35a1bc1cc6b66b0d89b363356a9ab50d96b30e70d96b4d5a1ad9186c6cd8e71ce0ec738dc0d9ad1b360d9b1b361b66c18d95b36326cad9c51ad9a6c4d9ccd8d21ab5336c9cd41b670db06ab4e715a8d9a6d362b50d699ccd5a8360d61b8d8cd9b18d6c6b1a6b4d8c363b1ce1ce1b386d8dc386ccd9b0e70d9b0d99b361cec1b072b40
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8e3663b361b8763b036c71b6386cda366cc366c6cd80d6c9ad1ad35a1b2d9b18d6c8d96d26cb640d69bb0b713699cd9b06d9b06eb0db3406cb35366d19b58c6b33a60d59a9b3633671b318d96b300dccd86b366c6d86d81ad3635a6c35b26b46cb64e5a06d99c8d9731ac6ad93580da7472a74e369d06b5b135a36731b61d8e135b3626b646ad9b135aa06d37235a6d1d3326b4e8d69ad00
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrrrl part_llrlrrrlrrlrrllrlrlrrrrrrr

theorem part_llrlrrrlrrlrrllrlrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrrl part_llrlrrrlrrlrrllrlrlrrrrrr

theorem part_llrlrrrlrrlrrllrlrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrrl part_llrlrrrlrrlrrllrlrlrrrrr

theorem part_llrlrrrlrrlrrllrlrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrrl part_llrlrrrlrrlrrllrlrlrrrr

theorem part_llrlrrrlrrlrrllrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrrl part_llrlrrrlrrlrrllrlrlrrr

theorem part_llrlrrrlrrlrrllrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrlrl part_llrlrrrlrrlrrllrlrlrr

theorem part_llrlrrrlrrlrrllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlrll part_llrlrrrlrrlrrllrlrlr

theorem part_llrlrrrlrrlrrllrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b5b26e437388eb1d9b0737381d94ea876638d86d38d58d66c1ad936c86b4d68e6a399b0d8d0e59bb437a0763639c366c1bb0e76703c37986369b1699b2d3364d86ab4cd9ac0d9cc733a61d8d9cc1ab5356a03ca751b2b535b26e43569ce21d71b0ecc8ecb6c70d973076c6c40d6a6adc51b54d5738a0ec760
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34d66ac366cd60
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36b436c2f1e1359ad1ab5355a86cb59ad05b4d5a8e5ad42366c733986d8d9b066b4d6c369b3826cad4d9b15ce28da69b3634cd35a69435a6ab5473359ac0cd5a9acd5a1ab58d9ab410e65a9ad368b5a6d11b36362e69c4d9ad1b361b66c19ad6366c36cd820
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1e6c783ad8da0db3a6b5439b06d9b4e57286cdc03d8f90e707b1d87381e5a6ce346cd8cd9b186e366ccc0f6738c3b363366c60ee1d9b38c00
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6db3674b50d9b03719c9b9ad61b680d66d8d3636c69a36356a46b53a66a399a5cd8d8e49ad935a35b1b4724371ad535a7472a073b383ac766d87380dd60e74ecc1c3666d9c370e61ab731b11b39c364d98d9b1b261ae4d68d5a6ac1ad3959ac366cd803e63ce0ee38766c0ee31d9b07b1b61ce0ecd8d9b0d9b3600ed721d98eccd9b007b361ce3b361c1db0ed9b07601d69ad0d9ce1b61ad35a1b8e366b4da1b3603ce8d9b0e67381d69ad1b3686ce366c07a9ada1cec0dad3a35a6b43a746d368036d8e35a6d0d9c6b4da0767386c6b361b38e71b3686ce7003738dc3b135a6a36731a639c6738c3b361c6cdb1b4367380d9b38ce718766c38ed98dac1e7000
  decide +kernel

theorem part_llrlrrrlrrlrrllrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrrrrrl part_llrlrrrlrrlrrllrlrrrrrr

theorem part_llrlrrrlrrlrrllrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrrrrl part_llrlrrrlrrlrrllrlrrrrr

theorem part_llrlrrrlrrlrrllrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrrrl part_llrlrrrlrrlrrllrlrrrr

theorem part_llrlrrrlrrlrrllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlrrl part_llrlrrrlrrlrrllrlrrr

theorem part_llrlrrrlrrlrrllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlrl part_llrlrrrlrrlrrllrlrr

theorem part_llrlrrrlrrlrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrll part_llrlrrrlrrlrrllrlr

theorem part_llrlrrrlrrlrrllrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b8b3962dad1ad5a85a74dab42c4e9b45a7368b16cb56a35a5ad22e4d5ab51ad2d691688
  decide +kernel

theorem part_llrlrrrlrrlrrllrrlllrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b66c4d568d5ccc64d5ac6d46b56b41ca35a7474c6b4d68d69d06b4d686b6a6365b1ad6980d5b3346d68e6b416ccd359b4730e26b66c4d5a3574cc6472d69ad0d6c5b36235ccc71356b46d46b4d68d5ad06b4d680d66b345b36689b4ad91b52dac4d5c87333671cc359b1ad98369b366835728d5b33469b34d99b09b92b5b3440
  decide +kernel

theorem part_llrlrrrlrrlrrllrrlllrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cccd9b18e6b46b4d91366c731b3636c1c8d6d31d3685ccd3671cc34369b4b54d95a873336c63646b5a6b4365a35ac703966ccd8d66c26d8e3663a6d11ad8cd9b1c365b26cb42d9b1cc6cd8d9b06e21b56a4d5b23699b4e173336c637103671c6cd8e1b58d86b698d9a6b36072b946b4d66c6cd8da0e6ad9a0d95b2872d366c36c66d8c6cd36636cd80e6c59cd8b0db38d86cd99c6cd8e06cd8b366c580
  decide +kernel

theorem part_llrlrrrlrrlrrllrrlllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrlllrlll part_llrlrrrlrrlrrllrrlllrllr

theorem part_llrlrrrlrrlrrllrrlllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ace8e6359cd1b3838b59a6cc6b35a359b414d6b58c65b34d666b0a356ccd1c5b334d66d1cc326cd62d5b3450d66d4d1d33741ad35a3659d341e36b416b35a359ad0d726b46b35a0c9cb5a3a35c6b472d68362d69ac6b4c6b4d68d69ad064733c398e59cd1b3836d1b5a0b59ad1b386b35a359b41c4e99ad6386e16d334d69b46d30c83669acd61b4d6c1b636c1b5366cd0f06cd63668d9ac6cd60d5b318d66b34d61b34d6b036669b363986b3635b341b9366cd01ad2d56a8d696acd580
  decide +kernel

theorem part_llrlrrrlrrlrrllrrlllrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3698d9e0e71b3631b36b60366c6cd86d68d9b037499d335b43721b358e670d9ac6ce6035c9ad691726ad94d5b4a2d90d9b1b386e36366c1cd68da6b426cd8d9b0d9b1b360e46b68e359b46d83a742d9b1b31b358d9b068371ace1c6e31d68e6730eb61d9b01b4cdad836cc359b46c6d9c0d9ac6cda61ccd8e66c06b4b5a4d696b48b9b135a56b64c9ad2b6c9c45b3621ace66c6c6ce6383a5cc6ce63670d9b1b36035a5b326b4b645b3626b932da6c4da65b3622d9b10366c6cd86cd8d9b06c6b36366c6b435b1ad981b333663669ac6d9a0d731b34d66c078d9b0eb4743ce0d9b1b8d86cd8d9b06d83966d9b0d86d8cd98d9a6cc6cd8d9b006ad4b966cb1356a5b8b371620
  decide +kernel

theorem part_llrlrrrlrrlrrllrrlllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrlllrlrl part_llrlrrrlrrlrrllrrlllrlrr

theorem part_llrlrrrlrrlrrllrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrlllrll part_llrlrrrlrrlrrllrrlllrlr

theorem part_llrlrrrlrrlrrllrrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738d6b135b46b56b0723671cc6d9c1a6b6a6369b0357331d3687333671cc346b4d5a35ccc61b66b0e70da98d5ad1d46b4d68d5ad06cd80d6cd16d89b2e474b6935c86ccd99a3669b60da6d60d5a8d5ccc5acd9b09b4b6c40d5acd1ad687386dac386b4d398d6b4da0e535b31b35a0d5d3346b635acc1b6b01ad358d9b0da5c9ab46b936980
  decide +kernel

theorem part_llrlrrrlrrlrrllrrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccd366c6cc34d66b1b3636684d6d315acd66c2357331a6cd3666c274ad6cc436731b386cd6366c1b89b36366c369b1b360d1ad8e8d71b46b60cb669ac6cd6366c186ccd366c730dc4d9b1cc6cd8d9b068d6d3196cd366c730c0d66cd86cd86cd86d4db0f06cd358d9b1b3435ac4d9b346cd83669b3361b34db06d36b01ad5a8d696ad40e95b4a6d8b51ad35a394db1b41ab6668ad69acd853a56d628d9ab16b6629ad35ac8e507334b969ac36b46d87319b4d8d8c0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrlllrrl part_llrlrrrlrrlrrllrrlllrrr

theorem part_llrlrrrlrrlrrllrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrlllrl part_llrlrrrlrrlrrllrrlllrr

theorem part_llrlrrrlrrlrrllrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrllll part_llrlrrrlrrlrrllrrlllr

theorem part_llrlrrrlrrlrrllrrllrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8b4d9b45a2d69ad16c9ad4d6a2d91366d1726d35a2e45ad35a2d935a9ab5173888da6b5a4366c5a6cd8b45b4d68b9366d17226d35a2e4d9b45c8b5c9ad916d89ad356a2dc446d35ad20
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x74cd35a7474c36b46b4d682d69d1cc6b4d68d69c1c4dd31b85ab699a3237331ad635a6b416ada668e26cd8ba990d69b46d31ad35a3969b41ad366c359b1b3605ad35a35a7435a6b46b4d6836b4735a09b53359ad1b50d96c9b2d982d69d1d31ad35a35a741b8474cd35a74730d69b361b36366c0b5a74731ad35a369c1b5a369ad04d7531b2d4d96cc16b369c68dc20
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad8b66c4e5b4db0dc16cd88d5b4cd1ad366c366c6cd8135a6b46ad686cd8b5a6b41ccd6b1d08d69ad1b4e1b362d69b41d2d9b135b31721d335ac70d9b16d31b362d9c40ed466cd8d9b0d6c6cd81ae9ad1c1b5a4f0d9b1b361b36366c0f19b36366c35a6b601734e8e635a5a7346da4e0d9b1b361b36366c09b362d9b139b4cd6985b362356d38d1b36366c366c6cd811b362d69ad0d6e316cd88d6b4dc39d06d874cd9b1b361b36366c0d7368e04d66b46d46b4d68d5ad074b66c4dcc5c80
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrllrllrrll part_llrlrrrlrrlrrllrrllrllrrlr

theorem part_llrlrrrlrrlrrllrrllrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a366d0d9ad1b36835a6cd86b358d66b02d69ad1b4d686d35a366d06d68da6b42359ad1b51ad35a356b41b2d98d99b3816b4d68d69d0d69ad1ad35a0e6c23674731b3636706b4d9b0d9b1b3605b4d68d9c366d1b360dad1ad35a11b53356b474365b31b3366c0b69c69ad35a369873704366c6c6cd8e1b36366c36cd81cb70e8d6c71b1b5a60d69ad1b3686cd68d9b01b35a5a2d9b1366c5b3622d6c9ad691366c5b626b45cb9397226b4b66c4d6c8b6c9b6445ad69396b5221b363636c70d66b1b1ad368d82d9b1b361b36361ad359ac35a6b3582366d1b46cd8d6c1b36366c366c6cd816d35a3670d9b46cd835a6b46b4d6820
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cda63b0db1c359b1ad26d6c391ce1b4dcc35a3982d9b1b361b36361ad35a365b272e435a6b46cb6413a5ada8791b363a368dad307336366c3b1c6b1b3605ad3a68e678366b46cd8356a6c6cd86ad4d5a8d726c08d69b363645b63366366c6c6b4d8274d6c71b3636836c36d26cd8d9b0d9b1b3606da0b6669b38e61b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d34f43c6366d346d6c3c0e66c6cd878d398d9b02da7346ce1b35a366c1ad36366c35a6b46b4d813749b3635b0d9b1ad81cda66d381cb5a5c366c6cd86cd8d9b03726cd8d6c366c6cd805b4e34da5a6d1b930d9b1b361b36366c08e66cd8d9b0da6b606d8768cd9b1b361b36366c0dad05b334d9b1e4366c6cd86cd8d9b026cd8b5a6b436ba45b36235b4ce706d874cd9b1ce1b3639b035b4da37010
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrllrllrrrrl part_llrlrrrlrrlrrllrrllrllrrrrr

theorem part_llrlrrrlrrlrrllrrllrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrllrllrrrl part_llrlrrrlrrlrrllrrllrllrrrr

theorem part_llrlrrrlrrlrrllrrllrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrllrllrrl part_llrlrrrlrrlrrllrrllrllrrr

theorem part_llrlrrrlrrlrrllrrllrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrllrllrl part_llrlrrrlrrlrrllrrllrllrr

theorem part_llrlrrrlrrlrrllrrllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrllrlll part_llrlrrrlrrlrrllrrllrllr

theorem part_llrlrrrlrrlrrllrrllrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b4d9b168b5c9ad6916c9b5356d28b91369b45c9b5356a2e45cb5a4da5ad22e713656d29b2b6991736223726b5a4366c5a6cd8b45b4d6b48b9369ad945c89b4d6b48b9366d45c8b5a5ab526ad4b56a45cd89aad653656b4a2dc446d35ad20
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a369c35a6b46d8b4da0dad1ad35a0b5a6b46b4da1ad35a35a6b41c4da99acd68da86e85ad3a3a635a6b46b4e8323699a6d2d368da61acd68d69ad05ad368e98d69ad1ad3683626b6a63750b999ad38e6190d726b62d1ad8b4e686e2e9ad9a135e235c9ad8b41acd63566ac3566ac6cacd9581cb535a35a6b439cda1b58c78e6172d935a0dad1ad35a06d8b35a35ac35b626b46d8b35b48365b31accd59b035a6b46b4da1ad4d68d69ad06e81a6b62d39a39a70d69ad8b46d2d39ad88359b1b361ab356359b02d69ad1ad3686b935a35a6b41b35a35a6b4135ac71b62cd68d6b06cb64d96cd816b4da3698d69ad1ad368375820
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cd6b0e366c6cd86cd8d9b03c66cd8d9b0da6d035aa6b4d686daa1b36366c366c6cd81b5b0e366c6cd86cd8d9b00b6a6b626e878c6cd8b4da9b3623a6b62781b36366c39726c733604d9e316b4d686da33a6b4d99cc1e0b678c46e3366c66d30d733439ad89e1b36370d9b1b81ba3366c7361b637008
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ab65a366c4e6b5839ad61c36c6c5b89ab58d9b11ab658d6a6b439ad580e71c9cc6e34d86ada370d5ab44e6e1d2369ad9a1b4c6e8d80b66c5a6b58d1b58d9b136d41cb9b51366c5c8d9b169ad58d9b106d2b5356a39726b43669acd856a6d62b51ab568b713696d204d6d631b36366c366c6cd81b935b1c6b6381b63366c5b50d9b1b361b36366c0e5ad68c6cd8d9b0d9b1b36016d34dc8dc6366c5a6d35b11b535b1370366c6cd86ad36366c08
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrllrlrrrlrll part_llrlrrrlrrlrrllrrllrlrrrlrlr

theorem part_llrlrrrlrrlrrllrrllrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b6a3366c6e1ad8dc0e66d8db0e7036a9b3626e86cd8d9b0d9b1b3606db0e366c6cd86cd8d9b00ba69d1e31ad8b4e9a3a6b62781ad366c359b1b3604d9b16cd89e4db1c6ce0b67311acda71c8d69ad1ad35a08dc6c5ad35a1e335b1ad87382de1b11e33717235ccc39b6271b363366c61e3366c71b4e026b4d68d5ad0d69ad1ad35a0e96cd89ae58ba40
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrllrlrrrlrl part_llrlrrrlrrlrrllrrllrlrrrlrr

theorem part_llrlrrrlrrlrrllrrllrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrllrlrrrll part_llrlrrrlrrlrrllrrllrlrrrlr

theorem part_llrlrrrlrrlrrllrrllrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b3630d9b1b360ead1726b0d66c6b586b66c46e4cd9b1b506d66c368d9b1b91b06cb664e5b235c9ad0dacd986ce616d35c80d9a5a6cd8b45aad366c5b226cd8cad9ad2d911ada4d6b486cd8b66c4e5b22d9b16cd89cd8b66c44d9ac6cd86cdc15b362d9b1366c5b362235ad26ad5a906366b631b1b6386cd8d9b0db36074b66c7437235b1b46d9b06da7035a6b46ce686cd68d9b406cd9a5a2d9ad1366c5b3622e5ad26b4b5a44d9b16cd89b2e7116b4b5b135a5ad889b34b66c4d96cd88b5b3626b66c4685ad2d5a935a5ab5220
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ae4d6c5a366c69d35a4369ae46cd9b1a0db466cd8cd6c616b535a1b63669b361b0b69ad9036a66b6a1b91acd68da8d6cd88e96b4ba06b4d68d69cb439729ad1ad35a0395b297362cd9b1689b2b9c58b66c5a6cd8b445b3626e2dc4e2d9b16d89ad139b173626c5b362d9b135a22d9b4435b1a6d6b06da31b35b1a399b681ad35a369ad0da6b91b3681d335ad631c35a6d1b4c6b4d68d69b40738b36c58b65a72d13659b362d16b4d69688b69b44e5a6d16ad49ad8b6935a2da5a6cb445b4d7220
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrllrlrrrrll part_llrlrrrlrrlrrllrrllrlrrrrlr

theorem part_llrlrrrlrrlrrllrrllrlrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4ce5b18db360db1d4366c6b4d35a1b3631ad8d5b1b2d60d6c61b5a36b4399cd81b34da68d9b1b6636c0d9a66cd8d83672e46b4d80b66c6cd986cd8db06b4d56a8d9b19b3626b6335b10d69b346cd8d68135b19ad358d6b06da61b3635b0dad2365b363681cdb0f0e670e678c35b1acd5b0735b306b6339c1b5a3c39b1e016ad36b1b362369a6da0da6ad1b363369a0da5b272e472e4e61aad4da56ca35b19ad89cce408
  decide +kernel

theorem part_llrlrrrlrrlrrllrrllrlrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a39674b83716cd88e5b1c6b4d6356b40d73349d2db11b36399b836cd20d96c74b91b86b3968e706cb635b16c8b59b2d446cd98d69ad90da6b3568359b3466d306cd2e70dc6c5b3a0d99c95b33639c6b42c35ad1b1ada4db06b35a35acc6d81ad98d8cd5a6cb4603365cd689b362e46b2d356b1b3621adad91365cd5b08da6b4b906b4d635a6cc2b53669ad36615ca365a6cb45b3626b365a8b66b44365b1ad856a6b4d9b0d6c6cd82b651b2d92b6536669b363615b368a04
  decide +kernel
