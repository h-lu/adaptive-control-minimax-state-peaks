module

public import PeakReview.Proofs.MixM4.Part0008

/-! Mixed root 4, leaves 175894 through 195421 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrrrrlllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b358e71ab60d6c6b361cd6c0d9e706ce70ec0ecb46b4d9b0d6b41d5b2366cd86d80d5cd363e1c6e06b3639c9b0ec71ae1cdb1b0e6c0d71ad1b33a359c9b301b3b1cd8d8369ad86b36367306e8d9b35806ae9c6c770ec3706b363c69b31b03b3346cd8ec746c366c6ad3600d9ce86d86e38762e46cd9b0db0da70dad1b1cc1ad8d6c369b1cce7039d1b36366b035b1acd68736839d1ad8d6c1b39d06cdb4370366c78e31b363669b06cd3569ad0d9b3606cd8e71b0d69acd8366cd86d803665ca6d38b991cda8d8b71c4d66ad31b616cd5a37086ad6395a6ce2e640
  decide +kernel

theorem part_lllllrrrlrrrrrlllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrlllrrll part_lllllrrrlrrrrrlllrrlr

theorem part_lllllrrrlrrrrrlllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1dd1c6ce1b3743c1b360e5c9cb91b361cb4d6c3a746b635b8c0e6b586cd9b341b8db5a03671b386e38dd1c03b326b62dd471bc8e1cdc3c1b3603ab472d3671728735ad036764ec8761ba8e0
  decide +kernel

theorem part_lllllrrrlrrrrrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrlllrrl part_lllllrrrlrrrrrlllrrr

theorem part_lllllrrrlrrrrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrlllrl part_lllllrrrlrrrrrlllrr

theorem part_lllllrrrlrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrrllll part_lllllrrrlrrrrrlllr

theorem part_lllllrrrlrrrrrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d798f0ec5b81e5b186d33c71d383d34da06ba435ea28f3363661b361ad6c6c1d9b1b30cecc1d4d69b1b8d83aa6741b336563b30ea99d0d5b363661ad681ace39a3669cd0da746cba1ad3a3a6740d9b0d9ad1b361b56a35ad81a399b1b31b62e4e9723a5a6c1b31b363663966b46b360c366c6cd86ce63c356b461b4e366721b356366c3a674c6da1ad35a360d69b1ad33640d66c6cc6ce358d99b06cd86cd8d98d6b46b60d1b66c6cc364d5b36366186b4d8d5a99b360d9ad6c0d9b1b46b35a38d66ac1b3365b36003d996cd68d9b03adc6e03b32759a0eccc759a861ab5ac335b18ea67523a99d631cc39b1ce19b49b36366c3366c46cd39c3371356cd866b3620d9cc6b474d8d8ecc6c6c35b1d1ad58ec00
  decide +kernel

theorem part_lllllrrrlrrrrrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7a2af387a38731d6c6cc6e8d9b603bb01d71b273686ba6d0398ed9b1b307b0f4d00d9b1cd866c9b36366c2dc711ad366c3399c636cd866b6c21e38b9369b17388e71ce16e49b36368b66c40e95a9d2cd472d399a1ce34d8e674d6c1b1b8d0d736199a9ad9b1b4333cc640
  decide +kernel

theorem part_lllllrrrlrrrrrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d3acd0cce9b38d98d9b60d6d8db01e6c6e0e71d36c06f196ce39b0d9b1d3b00e5b38d366b61b335b006cb671b3986d360e59b36875b1ad80f4cc9e6c6c720366c6cd86cd6366c1b31ce358dc6d8346ccb66c6cd834d99a6cd8d9b061b32d66c6cd83670d9c69b363661c8ecc9a76668c1b35ac370ce6e1b84d66b472d361b36b419b5359ac39b0c366b1ccd86d63672e066da35b0dc6d831b36366c3969ad1cb4d83359b1b361ab4d6686035b1ad1cae51ccd5a86cd8d68d6966ca369c72b506cce5b360db60d99b2d9b06b5b01ce36c6d83998d9ce1ac35cc6b46cd9a359acd41cd8dc3674e81d38d6c6b60d99c0e66b635b06ce1d86b69b4331b4cd59ab46cd8371b0dad36835b3635a1a700
  decide +kernel

theorem part_lllllrrrlrrrrrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrllrlrl part_lllllrrrlrrrrrllrlrr

theorem part_lllllrrrlrrrrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrllrll part_lllllrrrlrrrrrllrlr

theorem part_lllllrrrlrrrrrllrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x762aee8f0dc1cc759b366c0eb701d6c6cc73a35c6b603af0de03b33661e9ac0366c6cdc19cb31b334d9a6cd83366c6c46cd358d9b0cd9c7463b34d619b5b0c1b638b64d9b346d866ce23746d8737066d9c31b36366c35a6b350ce673841e33b870e674c366734d878d34ec6c7300
  decide +kernel

theorem part_lllllrrrlrrrrrllrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x734e70e66c36731b33c7036c6c369b1ad8d9b0366c6cd86b6366c1c9ccdb60365738d8e71cc1ad3568d9b0d6b4d681b33366c73360d9b0d6b4da03665cd39c39a6c1ad8d86ccd9b1b3606ccd366c6b360d98d6b63681e9d19a366c6cd86d69b03b363661b363cc039b61b535b06e36d81c9b8db60db831acd8e66c738366c6b4d68366c366c6b361b366c1c86e37470e68e73686d366c36878f1c06ad68d9b3435a6c733b18366ad686d68d69d8ce40da6c366b61acd6c1b68e6b5a06cc39a731ce1ce3b1d072ccd98f19b30d96c66cc74cec606cd86ccd8e69b0d71ad1cb8e5a0e4399ad8d7306d35a36e06dc36706ccd9b1ccec60d9b1b361b8dad035b4d68738dc00
  decide +kernel

theorem part_lllllrrrlrrrrrllrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1af31336ccd98d66b1ad39c0735b1b361b369b01b66738c36ccd981b2ec7878e1f0f0e9e6036669b66ac3c71e380ea79c6680
  decide +kernel

theorem part_lllllrrrlrrrrrllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrrllrrlrl part_lllllrrrlrrrrrllrrlrr

theorem part_lllllrrrlrrrrrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrllrrll part_lllllrrrlrrrrrllrrlr

theorem part_lllllrrrlrrrrrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d9b3703ad0ed71b3079d380eb5c73079b381d3acc0f2e45ce746b986e36d80f9d0ec0739b46c738dd03c9c8e5ccd8d9b8366b61ad8d7301d9b46b361ba366d800e6c6e16e49b4d9b0db0ce6d1b846e39c39b8393671b8d86366c6cd86ad68d69b069b36366c369b3583072ad9c5ca371c5b49cdac370cdb1b10399a6ce70e58db1c1b636398d6d36872e8763606ae71b6c1ce0d74b34366e1b1ac74da35b1b360dc71b0d9d36872c03c9d8bd8473d9ba1d83b01e54ec55cd8dc2d0e7665a0759365d8e360e71d9c63b300
  decide +kernel

theorem part_lllllrrrlrrrrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrllrrl part_lllllrrrlrrrrrllrrr

theorem part_lllllrrrlrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrllrl part_lllllrrrlrrrrrllrr

theorem part_lllllrrrlrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrlll part_lllllrrrlrrrrrllr

theorem part_lllllrrrlrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ecde472b9770e01f0f07576cdc0ec3d687b03b3b1cd8d81ecc1d4ed00f7e101db1e70e70e63b3a791b2f1d807c6c0ece9ad8371ae607c3c1d6d363c7a0de1b80f3b26cbc400f791cad7880ef1c6c6f0c37c8f168368d997638d8c1f85d89dc280
  decide +kernel

theorem part_lllllrrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrll part_lllllrrrlrrrrrlr

theorem part_lllllrrrlrrrrrrllllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b39c39c6cdc0d6b1ad836c6ce61b356cd03a74b59ac61ce1cec8f06cc36e1e1cdb0db81ae4e7360d66c9b366c06cda366b60dac73581ccf1c36e1c6e6c3c0d66cc7336639c72cd806d335b18d9726cd8746cce6366e0db035a6b6435c9b363359cc706cd6d303a6b61cd87a3c03671cb9c374e81ce86cd9ac366d81cb3699b2365b23a743a5ce06b4b66c35b36366c0d5b346d9a6cd03a750d9b2e1b4d99c1b636c0dac66f09ad638de11b2dc61b4b6939721b3636369ad00
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cbc71d83669ce360e66dc3c1d87638cd9b361b9c1ae6036cc6b3586b98e365dc38e80ec71b61d8e35b074e370ec71ce0736c36e0d9b61b6c0d9b1cb3c60da66cd61ad9b06cf38706b4d9b0d9b360d9b5a3b006ce3670d9a6cd0f1c76386b5a1d9b0ec36c36cd1d86e600d69b346cdc1d3a368db27661ad8356b06cd8d9b0e667638e86cae65a06cd399b0e7474e835b276706b9c1ad935b360d9d3a06b3960d66b1b3987663a3b0ecd8761b983a65b1d38b600
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrllllllll part_lllllrrrlrrrrrrlllllllr

theorem part_lllllrrrlrrrrrrllllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6ce8d6c3b16c9ccd9c1ab35a76039b1d360da738d1cd684e6746e760ee0d78c1d38e70ed26e1d8e06d8f0dd1b61cdb039acd835a71b633670d6c0366c66c9ad3366c1ab4d6c9b66c06b3364d9b360d999b346b536cd01b64dc35b26e81b3634d9b1a3699b1ad3366826b66cd836cd68367638366cd9a1b5a1b3b1c0ecd8c6e87698e1ad9b18dd43ace1ba0366cd86d8735a36c1b366c371b0d9ac6d81b9336639b1b835a9b1b4e1b36c36d806cd8d8dc6c3572d983669a6cd872b5b300366c6c6e3709ccd6a63635c6ad8439b1b46d26b64d6c8d361ad8e71b60d6a366e135a66b4e1ad38d5a706d27363904
  decide +kernel

theorem part_lllllrrrlrrrrrrllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlllllll part_lllllrrrlrrrrrrllllllr

theorem part_lllllrrrlrrrrrrlllllrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x72e4e55b323a5aa3a6365b47472ec386b5a35a363a5b38375330ea6b61ba1ada6d81b6701b633636a366c71b8c6e506d2d74e31c3a5b94e035d4cc3ad471c99e3c39c26b34b669ad11b8d8dc6c3635a6c7343ab5878730d9cc6cd86cd8d8d66c6b341e3c39c0e66c6c6cd3586d9a3b0e61b363668d9a69b3350e9d873b0076334b59a4da5b4d878cd1ad2d69b0ec672072ad5369ad86cd86e1ca6b4d9b0d9b0e70e660d69b62b36560753970dc3660
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x75356b48d8e9ad91b0d6c672d3718e86b9366e0e8e9d19cda361ad39b81ad97206b698e5b4872d6c6367319ba38e4de1e0f2c0d69d2d72c6039e866e436c71b8e19d33a631b368db0db1c399c8d9ad1ce706cda36c1b638e701ce39c34f1d6a1cf03635a66ad635a18d6a7361a9ad366c366cc1b63b0d39d86e06b35398d9935a6ce1b38d9a0d9b1b61a6d36c37006cb935a66cb98d60d5a9b334e719a072e4b9726371c731ac6d8d8db1c396839e1b8738e19ad4da366c26d35a35b30d9ad1b43786e1b8e0d69ad1b36686cd636b073a370dc700d69ab9661cb2e6724db19ce1cb1ce6c3636c70e67201d3a4ec9d88e9d0dc74ea1bd00
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlllllrlll part_lllllrrrlrrrrrrlllllrllr

theorem part_lllllrrrlrrrrrrlllllrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x753b2336cd87660eccec70f40d9ce874ec0ec71b1d3a275a3c3b2d91d81b1ab53669acd0c6ad4d8d9c4d9b1b363b0d9c0d59a9b1b3a26d36399b1d46ce01b2d33a4d69cb40ecd1d9a19d98e8774e06ba63d8e81e38eb476839c738363669ab46cd8d6863b36386ce7076636c1d9a6c3667383ac6ce700d9b1d8c6d39c1a758d6b4272d58d6b0d99cb31ad58036ccc9d9b1a27564ec4764eb13a721d93b23b27643a9d4753a80
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d8ec70de60d8ecd86ad9b070e9ad86c74ec8c3d1c6771869d39334e71b1b30c752d50e763a1a6cb635b0d1ce34ecc761a1b671a339c7386cd8636cd3466ce4d9b0c0d6cd876706b66c36cd81ce8e741cb935ce0d66b4db03696d89ad9ae1b06ad396c9ad9b00e999d330798e8ecc7436730dce1d86cf1c1ad9ad83b383679c3b01e4ce93a63b2674c74e00dacb66646d65ab21b65b23ad06ccd5cc9ccb991ad4d5a80
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlllllrlrll part_lllllrrrlrrrrrrlllllrlrlr

theorem part_lllllrrrlrrrrrrlllllrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad9993b36318d6ccc9d9b1a23b27589d93ac43a9d91d93b21d4ea3a9d40
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36399cc39b1ce0d8d5ad1acd6863667361ad86b39c366c0d96cd86ccd9b06c6b66c3b381d68ecd0cecd87580e761b86f0d86c6b4da369d0c6dc3c3671b3836cd86d86d370d9c075a3b0ec75a0ec761ce0d8d6c6ad46b635b0635b366c1b66b41cce78366e06d9ac36b0dc7386cdc00
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd8e67638399b1ce3a7035a366b4736359ac1b3366c0ecd1b66c1b1acd9b0d9b3603ccd86ae66c1b1b3366b1b0d6cd81d4ea366b66b60ecd8039c74e86ce7078ed0dd81ac6b4da35a6b431b366cd837368366cd86dc1b6370366cd9b06d9b341b3668e6b60d6c6d807663b0ec760ea764764ec83ab4766c1d68ecb640d635b1ab586cd8d5ac18d699b398e71ce81b5a39c36b61b59b01ad9b1cce60e6c78eb406cd9b1b8d83669cd1b58db340d6cd8d9a1b36366d400
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrlrrlrl part_lllllrrrlrrrrrrlllllrlrrlrr

theorem part_lllllrrrlrrrrrrlllllrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrlllllrlrrll part_lllllrrrlrrrrrrlllllrlrrlr

theorem part_lllllrrrlrrrrrrlllllrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x738f0f2336731d3721b3637a06c3c71cf06d9b81b1b363a69cc366c738d8360d96e33926e33c8b7274e46e87370dc18372c5ce370e66e0c6cd71ae0d36c7386ce706872e5a4ec5ce3c3670c0ec6e1ce1adb1b60d99dc0dce86f01ce366a399b50d9b1ad8f0d961b339c6a06cdc366c3ac366c6da1b3636c1acdc71e30367361b39c1b3671b06ce6366c36b1b8d9d80db1b46d36ce80d9c69b35b0e6d439c73801b8d8ec6e1cd835b1b61ad98d6c0d99c6e370e70dcb06d8dc36b0e99b36c1b39b06cd9b86e0036ae591b596ccc87a36b641b33a9ab991ba80
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrlrrl part_lllllrrrlrrrrrrlllllrlrrr

theorem part_lllllrrrlrrrrrrlllllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrlrl part_lllllrrrlrrrrrrlllllrlrr

theorem part_lllllrrrlrrrrrrlllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlllllrll part_lllllrrrlrrrrrrlllllrlr

theorem part_lllllrrrlrrrrrrlllllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad4ea34d699b2d8e86b3395a741b48e718d9b19a6cd8da370e6c61b3398d8d366c6c7361b4d8c1b8acd95b28e655b2b6506d4d6a274e93a72342
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1abb2394ecd1a8d98f296ca935b26b646c6d8d6c236ab66475a1d688ea66b64795d8c1b31b2b3653566ca2769993ad3344e9c8e9c90
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1bb16d89ae46b49d2e9397235a6b903a3b2d935a3591d5a6cb51ab3581b0ed334675a71a30f29766624d738dc366c371b0c6d66ac6cd61b36370346b66c6e31ce3618dad3635a6366c7381a1adc66cc4ecd634d9c18ea9e520
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7334ec71e70e0e66c9d8e3cc780d9b1b360d99cc6ce61b38d9b4399d8733b01b3635b0d9ac6ce36700eb4799b21acd8d69b0d5a6ce399b06cd9b3600f8cd1f19b06c6cd8d8d9d86cec1b0da66b8d9c356a06e66c79d1b0ec1ad6cd8d9b003a69d9b0d98734e68738ecd1d0e71d3a06ccd9c1b4d6c366c371b366c0d9b61ab6365b06e3706d8da6b60d9cd806ce6359ac3b19d8c733a60d99b30d66cd8d86b4d8d9b1ac371cc1b366c6cd8366b346cd9c01d9b0dc7b039c3ac7474e8354d9b19cd8d86ad8d5b0e70e71ce039c6c731d33986a6e363670d9c36731ad00
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab993656dc38e703556ad4d835a6d86b4d6c1b1b636c2763b0db1d8399d38366d87335b06e3700e7651acd36573235a6b1ab3671b1cc03b26ad96d887669d883a69cc6c9a9ccd9366c6cd86873363b13599b36398d904
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrrrrlrl part_lllllrrrlrrrrrrlllllrrrrlrr

theorem part_lllllrrrlrrrrrrlllllrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrlllllrrrrll part_lllllrrrlrrrrrrlllllrrrrlr

theorem part_lllllrrrlrrrrrrlllllrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad365e25b6c8ec34f51da1ce0d0dcccbc6690f51372cb9c6e1b3861ab999b3178e39399b0c1b6b236b540
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x76c3c393d876c1e8f035c8f1c6c6b27638f1c3b26c9d341b436c6c6e26cd8e71ce06ce8e71dc0dc6e0db1b6135c733b06ce36741b3670dae60db1b700366c726a6ad931b3364d5a9b1b3b083995b4da349ad3998d9c6c9b6370d04f1e873c1b9c6e06b1d3c3b1c3a7274d9839d874e1ce8e9d035b307b0e63b478357339b6039c66cc3669d8e3986cd3b1d876381ad06e33c8ba74ec46c73750d863738c675a39743a7439c306cd8d9b839c6b60d6ce86cd706ce6374367386db01b58d8db1c6d8f40366d1b6361ccd9b06d35b0d9d1b3b06d0d9b1ae3670d5a80e71ce1b39c1b663c86cd8d9b8369b4369ad86cda0dd19b3637072e6c78073398d6cc367386c6d8db07533366cc6c73800
  decide +kernel

theorem part_lllllrrrlrrrrrrlllllrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrrrrrl part_lllllrrrlrrrrrrlllllrrrrrr

theorem part_lllllrrrlrrrrrrlllllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrrrrl part_lllllrrrlrrrrrrlllllrrrrr

theorem part_lllllrrrlrrrrrrlllllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrrrl part_lllllrrrlrrrrrrlllllrrrr

theorem part_lllllrrrlrrrrrrlllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrrl part_lllllrrrlrrrrrrlllllrrr

theorem part_lllllrrrlrrrrrrlllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrlllllrl part_lllllrrrlrrrrrrlllllrr

theorem part_lllllrrrlrrrrrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrllllll part_lllllrrrlrrrrrrlllllr

theorem part_lllllrrrlrrrrrrllllrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x764db398368d4d731b26d339c1ad9b1cc6e3606d53aa0db46c78e1ce26ce39c736c0dc61ce37434e71b8366a68d9b86e31d8d9a36c78f01cd8dc06cd34dc70f1c63573c361accd06d9339ac7391b1a36a5b92b036c71b8e1ce371b81ccdc6e0d8d9b61b70366cc6ce61ad8db435c6cdb0072d98d696cdc3606b98d96d0d99b361b635a363673035ac72ba56a0376398719f19a39726c6c72cd46cd8cd9b87380d5e36363c786c1cb4cd698d99b3073398d6c3671b8d86e370dc6e00db38d35b1d0764b66c6cc6b66c35b3600f326b34d738c1d95d3603666cd86b3706d8db075b0eb4370738d8e6399cc3666a6c1cd8d9b1ad1ce0f1b1acd8d6366c06d8ad4d568e715b280
  decide +kernel

theorem part_lllllrrrlrrrrrrllllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6b369b079d81ad383715b969cb0f637036b4db0d69b81ea768035a6cd86cd36c1b4e36c707368db0d9b6075a3ad0da71ad3a1cd9b0db601b64d5b398359ac69ace668d6b0366c6c6c9ad8d9b0dc7380dd2763398db135a6b46b66c6c01b8cdc70d7235a66d8e1ae4371b398738d99b8e0371b1a6e31b3634d986b6635b363406cd8d8e9c70dc71b8e0ecd86db06d38db1c0d69b36706cd9366cc1b635cd83c6da0db1b61cdb01d63b3436731b3961cce6367300dc71b1ac6d8e398d61b8d6b60e70da71b63c0de1c6e38367386cd86cd8dce06d638db1c039c6d8e1cd8dc39b1cd81b366399acd8366d8d86cf1c1ce366d1b0dc6d8d800
  decide +kernel
