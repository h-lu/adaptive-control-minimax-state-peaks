module

public import PeakReview.Proofs.MixM6.Part0004

/-! Mixed root 6, leaves 88443 through 105953 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrlrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdb0e6b61b0e6c70ee86ccd9b0d96b4d06e35b41d8d96cd1ab643c74e039b1d3878d86e34e61dd0b71b1cd8356cb1ab651ad4da86ce36700e6c6c6dc1b4d9b0d8d9b6839a61b3639c358e71cc6cd86e34e40
  decide +kernel

theorem part_lllrrrlrlrlrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ba369cb9b1e039b8369b361b36366c1ba39ad80de26b9e06d8e37360d6c6d86c1b8de272e6c701b36366c366c6ce66835b1b361b36366c0371c6e1b3636c361b9b0d8e59cb41b4e5b8e0f19b1b36370d81b36366c366b4d90d69b361b36366c06d9b0d63672d0f19c9b633c46d8e398e6c69b63036c71b6c1b3636c361b66c39639678b40dc9b38c72dc70e5b361ac1ccd98d69a39b1e1cd8dc1b32d935a06cd8d66b0d69a9cb98d66803c5cd8e1cdc3c36d1ad35b073701b8e72e60e6c36b46d6873837272db186d8cdc366c6e1b06e366b906cd8d9b0d9b1acd60dad1ad366c00
  decide +kernel

theorem part_lllrrrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrlrrl part_lllrrrlrlrlrrr

theorem part_lllrrrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrl part_lllrrrlrlrlrr

theorem part_lllrrrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrll part_lllrrrlrlrlr

theorem part_lllrrrlrlrrll : start.l.l.l.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b358d66b4366c6cd682d9ac6d35a1b358da6b4135a6ad46ad4d56ca1ad356a35a9ab505ad2d66b44d696b35a22369ad1b3686cd8d9b05ad3568da6ad0da6b46d35a09ad4d56a8d6a6ad50da6b51b4d682d69cb45ad35a26b4d68b69b444366c6cd86cd8d9b05b36369ad0d9b3609ad35a369ad0d9c6ce0b65b3626b511b36366c366c6ce0b69ad1b4d686cda369b04da6b46d35a1ccd16cd8b66c4d5a20
  decide +kernel

theorem part_lllrrrlrlrrlr : start.l.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce5b39c3b81ce367386ce700fc2edc3c03b1e1ba36c6b60d9d36c06dc3b0ec6d873873a36c6b601b636c366c6cd839d1ad8d9b03ad8e67306b638dd036c6d86cd8e1d368d9b1b360739b1b1b38d839b363666c01b6c70f16cda6d0db039b68786d68d698e6e0738d6c6b60e6e0d6c71ce87368d69c00
  decide +kernel

theorem part_lllrrrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllrrrlrlrrll part_lllrrrlrlrrlr

theorem part_lllrrrlrlrrr : start.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d3d8c3c5cdb43c1cdc3c39c6b6366c1b39b403d3e303c66e3a63706ce6d839b83a66c6e8e981b68da6cd839ba0e6cd8366c6cd86cd8e874d6c35b1b360769b50ec074e5cdc383c5ce31cdad0dc366c73600d9b1b361b36366c16cda366d0d9b46cda09b368d9b4366c6ce0b5a6b46b4d686d36369b046cd8d9b0d9b1ce0b66d1b3686cda366c1366d1b3686ce3616b4d68d69ad0d9b1b36086ccad66c64d5aca356b29ab540
  decide +kernel

theorem part_lllrrrlrlrr : start.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrrl part_lllrrrlrlrrr

theorem part_lllrrrlrlr : start.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrl part_lllrrrlrlrr

theorem part_lllrrrlrl : start.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllrrrlrll part_lllrrrlrlr

theorem part_lllrrrlrrlll : start.l.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb64d5b23659b1ab360d35a6b46cc3669b361ad366c16d4c366c5a6acd8b5946d35a1ad35a35a0d9ad1b35a1b35a366c1b4d9b0d9b1b3606b4da35a6d0d69b46a35ac6b35a1acd68d9b106cd8d9b0d9b18d9b1b61b36360d9c6ce1b362d9365a06cd8d9b0d9b18d9b1b361b36360e96b1cccd61b362d93596a0d9b1b3361ad359b01ad93a1b2d9365a8da6c3696b49ad2d9b11ad35b20b59b1b361b36363662d96c9b2d41a3566c6cd86cd8d4d68b6b1ad116cd8d9b0d696b220
  decide +kernel

theorem part_lllrrrlrrllrl : start.l.l.l.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b35ac35a6b358366d835a6b361acd8c6d8db20b66b1ad35a1acd68d69ad06cd68d69b3581ad368cd68da6b3586b58d9b104d66b1ad35a1ad35a35a6b41b5a366ad41b4d7235ad26b5a416b4d68d69ad0d69ad1b2359ac6cd686cd68d90d6c9b2d7246b4b66c4d9b172823a6d17273a2d1b4d6c8dc35b26b5a473826d35a2d9369b45b235b326cb51cd86d68d9a2e9b410
  decide +kernel

theorem part_lllrrrlrrllrr : start.l.l.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1acd6364d66b46c8b65b326cb51366b1acd686b35a366c45ad9365ad22366b466c5ab3626b4d68d9365b22d696c9b34b6443659b16ad3626cd8b6c4d9b16c8b5a5b3626b4b6446cd8b66c4d966c5b2cd9620da9ac5ce26d368b646b362d9b135b326cb645b535a21b362e7135a6b517388d69b4cad940
  decide +kernel

theorem part_lllrrrlrrllr : start.l.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lllrrrlrrllrl part_lllrrrlrrllrr

theorem part_lllrrrlrrll : start.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lllrrrlrrlll part_lllrrrlrrllr

theorem part_lllrrrlrrlrl : start.l.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1adb1b438f31c369d1d638d9ad18e66d63069d68ed90db0359d2e46cd686d2da4d66cb16b3562366d2d036e1e1ce369b60e6e06d8e8e9c6b3636d06cd9d406cda35b1b35a0d9cda0d6c6b361acd8d69b41cda369b3603ac71b35a3b07335b1d81ad368d69b435a6d1c35ac6b35a1acd68d9b101ad335a6b4365ad306d8e371b4782e9c6d35d236d06b2371b3647361ad9396b48e6d05ccdac636730d96b626b4b66c46b935ac8340
  decide +kernel

theorem part_lllrrrlrrlrr : start.l.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8b6c4dc6da17362369749b39d0b67384369d61ad8d66b05ba366c89b35b0d69acd60b6c6d11ccdad18b66cb135ac6b5a1acd635a6b416d3a4d96b48837169cb1cb936d16e21d368b64e7172359ab16b626b4d6c8b9b440dc5cdc385b370dc36d1b35a1cd826e36d0dc39b46d35b07360b66d1ad366b06cdb06b4d9b4359b1acda0db1cd6811acd8e5b8937166e2c7370e369ad1c20
  decide +kernel

theorem part_lllrrrlrrlr : start.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lllrrrlrrlrl part_lllrrrlrrlrr

theorem part_lllrrrlrrl : start.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllrrrlrrll part_lllrrrlrrlr

theorem part_lllrrrlrrrlll : start.l.l.l.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8e6c366c6cd8366c6cd86cd8d9b039b1b1b70d98d9ce06cd8d6c3cc6c6b66036669cd8d8e6706d68db871b66c3ce00e71ce1e6c1d98e1b3639c3b1c7606d38e359b18d69ad1b46d360ed8786cc73366c1b3636366c35b3601cb4e5c8ecd3666c0369c6b4d86ccd4366c6cd86cd8d9b06cda366c366d1b3606cd8da3c9a6ce60d9b1b361b36366c06cd8e70e71d8366c6c73360db31e706b66386cd8ec36cc701b36366c366c760d9b1b361b363983b61e1a6ccd986d9b0d8cd99878cd35a36669ac0ec71ce1ccd8d91b66c3b3601b33698d720
  decide +kernel

theorem part_lllrrrlrrrllr : start.l.l.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b2d9366c7338365a9b36366c0d672d90ec71c9ccd8d913671b361b330d96c9b63636706cb64d9b1b30726cb9365b2366c1b2d39c738366c66c34e569c0
  decide +kernel

theorem part_lllrrrlrrrll : start.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lllrrrlrrrlll part_lllrrrlrrrllr

theorem part_lllrrrlrrrlrll : start.l.l.l.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8369ad86b6359b40d9b1b361ad1ad8d9b0d9b1b360366c6cd86cd8d9b06b3635a6d0d69b46b4da06b9396e48d9b1b361b36390366c6cd86b358d678b906b368d69b435a6d1ad3681cb6935e25cb6c708d9b1b361b3636906ce5a366b4366cb646cd0d69b46cda1b35a8d9b40dc9cb6c706e38e6c78369c6d9b01b361b2dc935e3172e6c70c034
  decide +kernel

theorem part_lllrrrlrrrlrlr : start.l.l.l.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b358366c6cd86cd8d9b035c9b4b78c61b36366c366c720d9b1b361b3968d6c1b36366c366c6cd81b4cda68d6d8e1a7336c783439731b4cd78c680e5a72d1cb4db17887362d9366e16d88db4d986db41a1b36359ac3969e2d1ace6d17881cb6c70cf19b3636c1a39b8786cd8d9b069b398e6e0d9b1b360d0da5af18c72e6c70cdb1c6cd8db0681db43c34e66cc359b1b46cc6b660d9cb91b3586cd9723b303c67363c1b4e366c73606d3a636b0d9b1b360d66c6d1cc1b33663666a1af18e67363c0db1c6cd8e6c1b4e36cd80d99b31ccd9803698
  decide +kernel

theorem part_lllrrrlrrrlrl : start.l.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lllrrrlrrrlrll part_lllrrrlrrrlrlr

theorem part_lllrrrlrrrlrr : start.l.l.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8359b46cda1b368d9b0366c6cd86ce5a3991b36366c366c6cd80b66c6c6cd8d86cd8d8d9b1b06cd8e369d0d9b1b361b36366c068d9b1b361b36366c1b36366c366c6cc1db43c2d998db4d86d85b330d672d1b35a1acda5b236605b36364d9b1b23a79874e1b363a3a76602359ad1b35a1b35a366c1ad6366b0d9ac6cd81ad368d69b435a6d1ad368359ad1ad35a1ad35a35a6b405b36366c366c6c366c761b36360d69b46cda1b368d9b41ad35a366b4366b46cd6809b358d9b0d9b1b360d9b1b361b36366c0d69ad1ad396a1ad365ca3991ad35a35a6b435a6b46c82d9b1b361b36366c1b368e39c366b466c10
  decide +kernel

theorem part_lllrrrlrrrlr : start.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lllrrrlrrrlrl part_lllrrrlrrrlrr

theorem part_lllrrrlrrrl : start.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lllrrrlrrrll part_lllrrrlrrrlr

theorem part_lllrrrlrrrrl : start.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce9d0e70db38e6c6e06dc6c6cd8e701b3683a6b46e1ad35a39d0366b98db06cda1e3c36b41ad93636d1d86cda35b075a38d9ad1d80d98dad91db21b680e761b39c3676381ce8d6c6ce606cdc6c3671b3639b0366c6d86cd8e1b3636c366c6cd80d9cc73371b06cd8dc6c6cd8e01b936369b0d69b1b4d81b39c36c3a71b639b06ce9b40db1b61cce6c760e66b636c035a6cd86cd8d9b07368d69b3606cd8d9b0d9b1b360d6c6b61b36366c06d8e366c6d83b1c6cd8e70366c71b3b06cd8d9b0d9b1b3600d9b1ad35a1b38d69ad00
  decide +kernel

theorem part_lllrrrlrrrrrl : start.l.l.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce369b60e6e0db1b61b36366c1cda369ad80d9d8e1b3a6c1b636c366c6cd836c6d86cd8d9b00d9b1b361b36366c1b35b0d6c6cd81b36366c366c6cd835b1b361b36366c06cd8db0d9b1b360db1b361b36366c0d9b1b1b3986cd8d9b0d9b1b3600d99b31ad90e6e1e1b68da6b60e6e06e3a6d0d6c35b1b361b36366c1cda369ad806cd68d69b360d9b6835b1b361b36366c1cda369ad80d9b1b361b36366c1d36c35b1ab606cd8d9b0d9b1a35b1b361b36366c01ad3a0
  decide +kernel

theorem part_lllrrrlrrrrrr : start.l.l.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cdb1e0d9ce0db1b1b36366c1d368d6c6cd80d3a6d87336c78399ad8ec06b4c366c6cd86cd8d9b06b4db4359b46cda06cd8d9b0d9b1b360d9b1b361b36366c0678cd9b1d83a66cd8ec0d9b1b361b36366c1b36366c366c6cd80d98367386d874da35b1acd836736816d8e8e9c6b68db41b3a740d91ad36b4359ad1acd683746d366b0359b1ad3686b4da35a6d06b4d6c366c6b3580ba66b5a3b07336c7606b4da35a6d0d69b46b4da0d5ac6ad686b4d68d69ad01a0
  decide +kernel

theorem part_lllrrrlrrrrr : start.l.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lllrrrlrrrrrl part_lllrrrlrrrrrr

theorem part_lllrrrlrrrr : start.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lllrrrlrrrrl part_lllrrrlrrrrr

theorem part_lllrrrlrrr : start.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lllrrrlrrrl part_lllrrrlrrrr

theorem part_lllrrrlrr : start.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllrrrlrrl part_lllrrrlrrr

theorem part_lllrrrlr : start.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r (by decide +kernel) part_lllrrrlrl part_lllrrrlrr

theorem part_lllrrrl : start.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l (by decide +kernel) part_lllrrrll part_lllrrrlr

theorem part_lllrrrrllll : start.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x772de1c0f8366c6b586cd6366b069ad35c8d86b35a35a6b435a6b46b4d6834e5b49b4b5b11cc1ad8e366b1ad834d69cb46c359ad1b35a1ad35a369b419b2e4d6c5b48d606cd8d9b0d9b0b5c9ad18d66b46cd61b8d172dc4e5b22366c6c6972e4d626ce3632e65b26a40fc71e381ed06cd68d8d9b1c8d69ae46e86ce390d9ad1cd686cd8e46b4e5c8d6b4366e1c835a6b91b1b3636c46cb6935b236366c6c7321cb939723598d9b1b48db16d26cb46a6e39c36635900
  decide +kernel

theorem part_lllrrrrlllr : start.l.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e70d69b46b4da1ad35a35a6b40f1ad35a35a6b435a6b46b4d680de31bb1c1e337360ec71b06cd8da6c35a6b46b4d681ba3c9adb1c0d9b1ad361ad34d69ad00d9ce86b4d68d9b135a6b46cd886d8d69ad1b3626b4d68d9b106b9c35ce0db1c7386e39c0d69b46cd89ad35a366c43a6d1adc35b06b4d68d9b135a6b46cd880
  decide +kernel

theorem part_lllrrrrlll : start.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lllrrrrllll part_lllrrrrlllr

theorem part_lllrrrrllrl : start.l.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7789cda7339c0ed6c0e6ce637186da7339c00ef871bb43e00d69ad1b36366c16cd9b426b4d9b0d9a6cd82da6d11b36366c366c6cd834d9b1ad35b06366b1b35a1b358da6b41a6b935b48c1b36366c3669b360b5a6cd86ccd9a1359b361ad616b4da2366c6cd86cd8d9b05b36366c366c6cd831b358d9ad0d9b1b360b5c9ad910379c3cc3676366c1b3b039d1b674c6d835cdb006d8b68db1734366c66e391b35a33668366d173646cd8b6686b4d68cd9b1b62369ad19b2d900
  decide +kernel

theorem part_lllrrrrllrr : start.l.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d38db6386ec70366c7361d368dc0d9d8ec1b36366c35a6b46b4d680ec761b36366c1d8e366c6b607366c39c39c74e06cd8d9c399cc1ccdb1d8399b63b0366c6d8731b9b0e70366c6cd86b4e35a6d00e71ba70db0738d3668738ec6d8366c6c9b4da3641ce366c6d8366b636c0d9ce1b39c0e71b1b30d9b63b06cdb1d81b39c367381b3635369b473880
  decide +kernel

theorem part_lllrrrrllr : start.l.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.l.l.r (by decide +kernel) part_lllrrrrllrl part_lllrrrrllrr

theorem part_lllrrrrll : start.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lllrrrrlll part_lllrrrrllr

theorem part_lllrrrrlr : start.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d9c730ece39839cd8dc371b07366c6cd86b4d68db403b31e668736673439b63936680db346ce6730798d9b1b873637035cd86b4d68db435a6b46da01d3ac3b8ce46db469e300ec7878f078f0e781cd69ad1b35a1ad35a369ad039ad35a366b4359ad1cd680799a397239b36364db4721cd6b4726d68e406e38d71c3671b383674e1ad35a39ad0d69ad1d35a06ce9c359ad1b5a1acd68dad00eb1a736b46c9da30d9d68d4eb4600
  decide +kernel

theorem part_lllrrrrl : start.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.l (by decide +kernel) part_lllrrrrll part_lllrrrrlr

theorem part_lllrrrrrll : start.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e356cd1ad9836c36e1d38743c6cd8d69b0d9b1ad35a078d9a6b361accd69ac06e8f89ae6c780d99b361ab5a60db1ad98d6a80dc737886d3a1cdc273790d5b31ad43711cf23789ccd9ce8780d9b1b361b34d9b0371ce5b886ad698d6b4c0e74db6306cd8d66c366c6cd81cdd0d96cd1ab6600
  decide +kernel

theorem part_lllrrrrrlrl : start.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7a78ce6db07c03e8366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1ce0b66c6cd86cd8d9b04d9b1b361b3639c16cd8d9b0d9b1b36086d3634b66c6c4d71b196cd70d2355b3326ab66640fe1c6ed0f807e41b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd8346cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86b366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9c16cd8d9b0d9b1b36080
  decide +kernel

theorem part_lllrrrrrlrr : start.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b39b90d9b1b361b36366c0f1b36366c366c6cd80db98f072db1d81b70e366c6cd83674e86d86d9b01b398d6c1cf2373631cb66c76035b31b40e746ec70db6381b36366c366c6b4da0739d0d9b1b361b3635a6b40763366c6d83ce1d86cd8e6c0e746c6ce61b1b36399b0e703666cc6ce60dd8c6bb1d81d8cdb360d9cc786c1b3366c3666d300
  decide +kernel

theorem part_lllrrrrrlr : start.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lllrrrrrlrl part_lllrrrrrlrr

theorem part_lllrrrrrl : start.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lllrrrrrll part_lllrrrrrlr

theorem part_lllrrrrrrl : start.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0e761adb06cd8cd9b1a0ec761d8ec1b36366c366c6cd81d8d69ad1ad35a1ad35a35a6b40e7561b36b00d9ac6cd872d37172359cb906cd8d9b0d66c6cd681cba68d725cb9b18d0d9b1a6cd8da41b370e99ce0d9b1b361b36366c0e71adb1c35b6381ad35a35a6b435a6c6b4d681d339b0d6e269b98d600
  decide +kernel
