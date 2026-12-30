module

public import PeakReview.Proofs.MixM1.Part0023

/-! Mixed root 1, leaves 470867 through 490260 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrrlrrllllrrlll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b2d9b13a5e2398db326b62d1b64da0b5999ae3ca356139c5b2399a74bc4da3616b5649ab66a2c356c95d29b52a36d1b361b368d6c1b3636687526b8d70d66a399b386cd60b1b2d2d35a5e88da6356c6cd8bb11ad39720b9671a72e3ab4a356136b46da16e21b334d98b56b31356d3345d239a9b685c9ab64a0
  decide +kernel

theorem part_llrlrllrrlrrllllrrllr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x779987938e6b07c8e703ccd9e4e83678c399cd80e5e638f386b0e6c73560dc79c38739639b01f30e70f8369b5a47666d83c3b5186d3399b06cf31d0db27669b60f0366d64758cf1803e172e4db44e5b21cce366b4731b361ad9a3b01ec371cd0f1b8369c6b61b361b36b2368da791c0db361b5361b9a1ad334d69ad2d1b0d699b34d600f9c33a761cd878e701e670ecf38760da9d9b0e8373a7007670f38b90f85b534d9b6463726c86ce366ad1b31b6361b38d9a36c00
  decide +kernel

theorem part_llrlrllrrlrrllllrrll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrllrrlrrllllrrlll part_llrlrllrrlrrllllrrllr

theorem part_llrlrllrrlrrllllrrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x79c3f4f380f74037c786e39a1e37301e63e370e69cd0f1b8734e6803e386f8d8f83d8763478e600e78f0739e06ccd66879c358e738c39a68f3871cd98734e683a91ce3c70dc78f035b0e7389b86b1ce718e736235a1878d8d68f1e1ad0e8dc99a6d93748d85366c66cd8d45ab662879c3c35a6a72e4e643a71e70e1cd39a1e638e67341b335a6d1b08dc78f073c781acd5a1ce6639ce30e5c8e71ce661cb690d6c90f1e1ad1cf0da1ab6587368b9c4e5b231b8d8d93c6c72e433749c6c6d6936b48e6140
  decide +kernel

theorem part_llrlrllrrlrrllllrrl : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllrrlrrllllrrll part_llrlrllrrlrrllllrrlr

theorem part_llrlrllrrlrrllllrrr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7f842d6d368e64d9cd1c878e63366d1b1b68e84770f0d9a6a734d364371e638734e6874e399cd06cb7266886e3c3659cb0dc9b1d48e787387639c1ad58738b99397230799c9b30ece3239734e4e7139a734721e398cda6b46c6cda366c10f2cd872d64738f0d9674b0dc9b1ad9203a79987999c3b9681f073338d5b34c4d9b196365b361ce31b66364749b8d635a8d9ae1b3582c366659ad2c6ccd3662d6b24d583b33989d68e86cd8d65b35344e66c787461b4d8d9996b49b00
  decide +kernel

theorem part_llrlrllrrlrrllllrr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrllrrlrrllllrrl part_llrlrllrrlrrllllrrr

theorem part_llrlrllrrlrrllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrllrrlrrllllrl part_llrlrllrrlrrllllrr

theorem part_llrlrllrrlrrllll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrrlrrlllll part_llrlrllrrlrrllllr

theorem part_llrlrllrrlrrlllr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f42fdce1e03f207e4e19f18f33c50e5b9c7846b66d87383d303e473a803fc20
  decide +kernel

theorem part_llrlrllrrlrrlll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrllrrlrrllll part_llrlrllrrlrrlllr

theorem part_llrlrllrrlrrllr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1fdc707b8e70d9b807b3639c0dd9733407b0f9b87380f661ecd8d9b001ef38d8e71cc0dd973340db35b21d8db1e10de71ce1ce39c06f38e68e71cd806ecd366c0de38d6801e5bab660dea0d9b643e66c1bb2e6681b3603ce70f3836e389b71b1b3611b973137521b99d43c7370e708dce3626d96cd1007f30f98ecd80f47a03f71ce1b8dc06f38e70e71ce01bb360dccd9b01ef0e0f9c738738e700f66c1b5b36003de666cd81b87b2381f19b5ad83a6e38d6836c9b9b1ce10dd9b06d9b3606ec36cce000
  decide +kernel

theorem part_llrlrllrrlrrll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrllrrlrrlll part_llrlrllrrlrrllr

theorem part_llrlrllrrlrrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7f47b0781fb3838f47018fb3939876672d3607666b360e6b641d3b30ec9c0f38e633b5691b646cd8738e6c03ad66b439a395b43a9c6c1e62d9b19ad8d639b1ac03a7c7311d3ccd880
  decide +kernel

theorem part_llrlrllrrlrrl : start.l.l.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrllrrlrrll part_llrlrllrrlrrlr

theorem part_llrlrllrrlrrrllllllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x76793a1b3ac7606c3b3ac760d9cc360fa16cecd8d8d987599b30365b3626b666cd8d83c5b540da9b2d691d5b0f0e671b20d9e4f21b3b36363661d9a69b301b36a8ece1d875b0f401e33356ca6cd8bac46d9396873ad0d9746c366ad075a38e95a8d9acb43ac76a1cc738d803b38c7a66c1e66a760ecce81e8f0b69ba46c6cd6c8e7036674e8d3b1d86c0d6acd968d58e66ac6cb641ad56cd8d00
  decide +kernel

theorem part_llrlrllrrlrrrlllllllrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7a38b6666cda360d99ad3336746a0d6cd58d5399b1ab50755b34d03b1d6872e8d9c6b606cd56cd8875a3b360dd81ab9986ec636ba350ec755a0dceb1c1b6c0d6a1d9b0e8e556cb4e5343ad871d40
  decide +kernel

theorem part_llrlrllrrlrrrlllllllrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7d0b67669a6cc3b06b5a4eb6661ae06d35ac8f19b06cf274367669a6cc3aad40d9b51d8e3d180f199ab54d6972369d0dc6ad1b35a0f19ab46cd961d9c38e66c03a79987b1c3b8d81d9c3d0eccd86bb670f0074f23b387a06e933c671d98ec2738b74436734ec2d936960d96b49d5b34d0e5d41d2d6c93c6751d98f086b5a4dd23996c9cd3b0b5901d9c3d0f63b3839d81aecd9b0d9b00d9e4e86d4ecd8d8d98755ac03b387a1b676663acc03a5e27469b362ec4d73175b2236986ba2e4e5354e56a73a2e46cb4e500
  decide +kernel

theorem part_llrlrllrrlrrrlllllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_llrlrllrrlrrrlllllllrl part_llrlrllrrlrrrlllllllrr

theorem part_llrlrllrrlrrrlllllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_llrlrllrrlrrrllllllll part_llrlrllrrlrrrlllllllr

theorem part_llrlrllrrlrrrllllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7e42
  decide +kernel

theorem part_llrlrllrrlrrrllllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrllrrlrrrlllllll part_llrlrllrrlrrrllllllr

theorem part_llrlrllrrlrrrlllllrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1f474e18f670da366c3c60ef383760f3871d8e0f61bb07638ee1c06bb361aed9b0f01af30d65b336701b3e31d836b49d5ad0f501d9c3d0ecd86bb663c03674e86d4f34e1da7000f2dc8d8766c6cc6c1ae5b26cdc89cb9366c43d1e4e19b4d6b48ec7878c369b91b360d9b51d3a3b1e06cdb2366c00
  decide +kernel

theorem part_llrlrllrrlrrrlllllrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1fb1c1bcd81e70e3ce1c1f30f9c0e9d9c1e70e03d9b0fc60ecd86ce3b3680d9d3a1b53b1c0ece1e8766c3f31c06cd8d9d8ec00eee0de0ee1c78d98379c1bb079c38ec6b01f4f380fa0d9d86cd8d9b0ed41d361b93c636c1d9b0e671d9a9cd9a0399dc1b3399b0eb580dad275b0f41ba4f4600d72e4d972397272d907c9c2d9b46cd86ce361b368d9b0d9b46c079ec0f0e5b1b272e636990dd9c1f1c3b3607670e39b074ecd83c9c7381b366c35a8da71b361ccd9a00
  decide +kernel

theorem part_llrlrllrrlrrrlllllrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrllrrlrrrlllllrll part_llrlrllrrlrrrlllllrlr

theorem part_llrlrllrrlrrrlllllrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrlrrrlllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllrrlrrrlllllrl part_llrlrllrrlrrrlllllrr

theorem part_llrlrllrrlrrrlllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrllrrlrrrllllll part_llrlrllrrlrrrlllllr

theorem part_llrlrllrrlrrrllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7e8dd9c0c7b3871cd878c1e69b91ccc3b31d9726c07a7903e4ecc3b3a7436730d876731b361b03b319d9c7387630eccd9875603c9d91cc0
  decide +kernel

theorem part_llrlrllrrlrrrllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrllrrlrrrlllll part_llrlrllrrlrrrllllr

theorem part_llrlrllrrlrrrlllrlll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d6e22e5b8c7671b3607d03a798738dd86e0e79c06e66ccdc6c07b1c3ae383d386b74780e9cecd839e0d66cd8ecc3703a761d3b381d9c761b39c00e5b31bc87666cd83bb0dc3ba3800f98ece0ecd86f443c1f46f446d9d998eac073307b38d87c766c1cec06dc6b83719d8f383cc767007cd9b0ec0dd8ecd0e7603573389b3b0d9d8366c733a80798ece0eb361e76706f00ece1f621ed9c3c0dd3b30dd003b8f31e76073b07663b0e9d80d56cd89d3730e67b1c0d9b31d33a036a6b4b66c47671b0eccd83b16cce670762da80f46f611b3b1e781bc1d98ee0dc06cda8ece1d9c1e746e0eb36000
  decide +kernel

theorem part_llrlrllrrlrrrlllrllrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7c8b6e31d9c6ccdc6c07e40e5b36361b38d9d0ed8db01ce8d6c6cd8366c79d01b3636c36761b383ad366c35b303a6b645b38d907936761b3b0763b0ece1d80e5b363986ba35d0ed8db00d99b386d9b1b361b36366c06cd8db0e71d86e383b36366c356cd006cb63719b8d82e9c6b587638c3a9ab9985b8e39d10e9ad85e89d8ec36c760e93b1d9873a84356cc674da39c7a60da733a06ccd8e71b1b8d82ec71ab99a1e63c3a81acd9b0b56cc733984e5c9ab663a8763b0db1d83a900
  decide +kernel

theorem part_llrlrllrrlrrrlllrllrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7b3c363b1c78e07936746cf30763b0ece1d807cd8e1db1b0399b38766c73360ecd366c01d99b383b3c370ec7878e03b363c877363879b1b0076ce6370d9b1b03666cd86d9b1b361b34d9b00e6b366c27666c3ad0ec5ad9874a0ed3c879cce639d8399b1cc073b331d839d9a6cc3ab5800
  decide +kernel

theorem part_llrlrllrrlrrrlllrllrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrrlrrrlllrllrll part_llrlrllrrlrrrlllrllrlr

theorem part_llrlrllrrlrrrlllrllrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e63763b03d31d9b86c1e70d6b6367300f31ce3719bc3700f33670dc1d99cec1b381d9b1ccd98396cf30e67670074ec71cec1cf60ec781cec3b1d83a6cce3671cc01cb9c63ae63c1e761ce03cccd9c1e78761cec1ad3679873800dcec1b9c1d39c6b36703ce1b39b01e9d0f383b1b6c6d81e3973601f1c366c6cd86ce8d9e603763b06cd6c371ba035b3874e3671ce073b0d9d83b339983d3b0759ac03ad8d73072d9d9c1b3b38076c6d83ce1c6ec3679807339c70dc761d8db06b4d9b1d1b3639c074ec3a760ea6cd3666d000
  decide +kernel

theorem part_llrlrllrrlrrrlllrllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrrlrrrlllrllrl part_llrlrllrrlrrrlllrllrr

theorem part_llrlrllrrlrrrlllrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllrrlrrrlllrlll part_llrlrllrrlrrrlllrllr

theorem part_llrlrllrrlrrrlllrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7c2f5a1e83f3071b71c399b3660f3638d99b075b1b361bb0d9e00dccd9c1e5b383b638dc6c01f3870f98f380dd86e1e8d9b1ba39d81ce371ba01b366b0d8eb635b0e761bb01e71bb0dd80039e19bcc799b36063bb07a1b70db0f38dc6c39c78dc0373370766ce1b371b000
  decide +kernel

theorem part_llrlrllrrlrrrlllrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrllrrlrrrlllrll part_llrlrllrrlrrrlllrlr

theorem part_llrlrllrrlrrrlllrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f93ad9822ebc45ae713cccd9c0c7ccc7670766c3e907c0fa37236ceb31d80e9981f40
  decide +kernel

theorem part_llrlrllrrlrrrlllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrllrrlrrrlllrl part_llrlrllrrlrrrlllrr

theorem part_llrlrllrrlrrrlll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrllrrlrrrllll part_llrlrllrrlrrrlllr

theorem part_llrlrllrrlrrrllrllllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d9c63a6f4e0371bb380ece3a1b9d40e759ad86a1b93a61b9e5a0dd40d5ad31ad5a46aada9aa3a835b361db1d86ad9a0763c366cc3b68e072f44f5261d37638db1c0e5b361e6c761ab6680e9769c6c1d68bb520762f44d5d49d8e3623969aad9436d689d99b1c357521cb744e9aa074ba90
  decide +kernel

theorem part_llrlrllrrlrrrllrlllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6ece0f2d9c3671b8d80f96cc0f2d9c1dc6c76607ad0e9b6c6c6d3601e58ed680e6b517926b5b846b4d56ca1b58bb54639ad985ae98c3b17a26d9a41d35b0b935a35a6cd85ad8eb426e2d0d99729ca9ad993657280f38d9b1b360771b35b01d3666cc7b1d80f6386cd63cda01ece0f38d9b1b3603b636371b074d99b31db1d801e4ec761b8ec1d9b1b603b1c6ce361ce3a743acd9a036b17666ccd83d50735a2f26b520ee363b306b93b1d86e3b0766c6d8074db636369b036b17669b38d83b5401ab6716a36a8d69cce9d0b66c46b35b47172835a5d32d351ab656680
  decide +kernel

theorem part_llrlrllrrlrrrllrlllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllrrlrrrllrllllll part_llrlrllrrlrrrllrlllllr

theorem part_llrlrllrrlrrrllrllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d6b4d9b03b39b40ece6c371b81f1c36c7700f670799ad366c076c71b360dacd98e746ec00f26ce8d9c3ad36c078cd9b1b0d9ce1dac06ccd9b0ead9a3a83745d3a41dc6c7660f274e8d9c3b3636c03a6db1c6b0762eae6687a00dccb4746bb135cc8d6cac1aad698dcaa0f361cf079b4367836c6c1dc735a0f3703d8e1cd8ee81d9b60d9e01cda35c6ce0f1e0d9cd87435dc26b6710ec71b36361b39d0eb5a06cdb0d71b3b03b1e06d68ba75235ae70c0733a98e90ece1bb078e3666cc3b21cbc8d61d37983b361e9d86b40dd91d2f2072d39aa35a6d0dd89d5a63c86b93606e46e35b0b9b44d68e786cd9866da366c31d35a2f443ad68e85e51a9d9b1b61ab6833ab668ea23ad49740cdb1b61ba10
  decide +kernel

theorem part_llrlrllrrlrrrllrllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrllrrlrrrllrlllll part_llrlrllrrlrrrllrllllr

theorem part_llrlrllrrlrrrllrlllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7cf81de80e71b347c38dcc7306d8d3939c3cda1cc736346b3603e3c70f1ec3e01b358e66cd0d67478cd39c03b87707b360ecdc0db38c798dc60f6707ace6079c63a6cd8c078b8cee199a3a66b6341e39c37a3c0ed86c770d8ec61d9b60f360f386e31e70e03999ce31d20f17b83b83b8c6e60f66c1d6d81e718ed8c0f363b06cd8f41ad9ad83c61e8b6358798d9b1da7603cd8db0763b503b178c7a8b601fb0f6079ec039c78cd87b0f0db31d8d81cdc33c6359d0d9b4d9b078c6cdb0e1acd680733e63b381e663ce307cc3ccc0f38679b0c6ad1e633ce18d5a86b4d8d5a39726c6b4d80f3d81dc1d6b3660ece6c0e9b3631e70d83e66c1d9b3366076718f31b36301b38e359b1ac3699acd8da00
  decide +kernel

theorem part_llrlrllrrlrrrllrlll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrrlrrrllrllll part_llrlrllrrlrrrllrlllr

theorem part_llrlrllrrlrrrllrllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f91f383ccd9b1b3601f6700f2f8781de6c781dc783ba07c0fc63b8f03b91ccf68f803cd8e6c1e878bb64e8366c5d673500f8e1e6c783b981e71e0f3639b03e478bb663b00035e4ef3383cce1cde40f00
  decide +kernel

theorem part_llrlrllrrlrrrllrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrllrrlrrrllrlll part_llrlrllrrlrrrllrllr

theorem part_llrlrllrrlrrrllrlrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1f84e9d69872d86e4d87ac3a75a7037506e4da35a6c3751b4d80de70796cc738d9b01eb660796ce0ecd8ecc0ec74ece3603cb661eb4078b4d748d66c3b178c7a2d1cb4d83d1699acd9b0ba784d686ab4d369ab00f1c66ce1cb744d636d26d0d9a6d8355b4d1ab641d9c63b363a0d9b83b38c6d83751bb21b4e61b7583740d696d68b4d46ad91d520fad0dba0e63746c6c1f84dd5a386d62f5186ec4f261f2d0e755ac3c0e7667206dad13c9ac8d789b50e99d99c86e4d80799cc731b3636703c666ce1b52d9935a39ac9b4366c6d8356a66d9346ad9a00
  decide +kernel

theorem part_llrlrllrrlrrrllrlrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f47b81ecd83b39b01f60f67075b3601d99b18f31b363a0e99ad83b331d99b18763c980f89f0e3cc783dc1ec1dc63b303cec1b8c770d86b361e6366c760ed3b06d8f0396c6b600fd09d8db0d68ec761ad0d6b1ad26b6369072f99ce0758f38c1f23ac0f319dc31ab1d33ce18d6a1acd8d8d69b1ad3803cdd9c0c7b31c731e607e61ee81d3b360ee1c1e9e7037670798ecd803d9b0f43b361ce3b80d9b1b4d83b31c766c3d81ccd9b007b1b47631b4d360fc2763a635a8ec71ad0d9cb1ad31b36372600
  decide +kernel

theorem part_llrlrllrrlrrrllrlrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrllrrlrrrllrlrll part_llrlrllrrlrrrllrlrlr

theorem part_llrlrllrrlrrrllrlrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_llrlrllrrlrrrllrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrllrrlrrrllrlrl part_llrlrllrrlrrrllrlrr

theorem part_llrlrllrrlrrrllrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrllrrlrrrllrll part_llrlrllrrlrrrllrlr

theorem part_llrlrllrrlrrrllrrlllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1f279e03f10db386e359b30766c6c6cec36e036b6366c36746cec01b99b383cb670766c6d86cec367003673686e3c1cdc361cda359b3a0e367361873366c6cd8366b1e740dc6d35b06d8f035b1b361b3a3676076b1c1b35b0d71b3a0f207a2e5b235b0d69ce8d8b650d9b1b361d3b0ec76075b311d35a8b65b21d3a2e4ec761d3a173a3880
  decide +kernel

theorem part_llrlrllrrlrrrllrrllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e9e4ece063b6386b3670f4ec06b5b1b360e6b1dd01b638d9b86c3ad366c36a0d6c6cd86ce8d9d81da41d36746ce70763b0ec7603b6386ce36743d8db00e5b31d6c6cd83b34d9b01b638d9c6dc0eb4d9b0d5b3401b3636371c6e0eccd9b0ea0d9b1b361d3b0e71d81ea43a6ad85d3a27638e9c33a761b10e5b31b66c6cd86cd366c06cd8dc371c7383b34d9b0d6cc06b58b569cce6135a6b662763c3a74300
  decide +kernel

theorem part_llrlrllrrlrrrllrrllll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrrlrrrllrrlllll part_llrlrllrrlrrrllrrllllr

theorem part_llrlrllrrlrrrllrrlllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e760dce0ee369ad81cd9b603763b06e76079b43ad8d9b03b872da6b600f31ad8d9b0d9c6ce81ba760e6d1b36701b98e66ccd83761bb0759ac1b8dd0ecd80766c6cd86cec3678e0376386b6366c36746cec035b3873b0e9d83a73363667303761b3b0759b360037386c6d9b839b81b9c373839b8d9ac1ce6e01e70e6c6cd837386cf036cd86cd9b0770ee0f38d80dd3a1ad366c371b3a06e9d0e6c6cdc072d99b0e71b33660dd1bb0766b079c3cd800
  decide +kernel

theorem part_llrlrllrrlrrrllrrlll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllrrlrrrllrrllll part_llrlrllrrlrrrllrrlllr

theorem part_llrlrllrrlrrrllrrllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e70d8f361b837386e707366d839b603b1b8d9b07639c1b9b0dcd83b1d877181e70d9b46cd9837386e39b036ce1b366b06e3743cd83b1dc00ecd8d9b0d9b1b3606dce1b0db9c37380d9b1d386cdc3ce3874039798f383d38d9b1b079b46d366c03ce1e70f3366c01b9d0d9e0db1cc36d1b36619b36c30ed8db06cd63ba06e6d8371e06d8db0d9b1b360ed239ad1acd9c1c0da6cd86e8d9d06736366e0c6b4d996a1b36366c36761b3b03b5235b1b361ba39d818e9ad45e89d3b0dc2d9901ec760eec0dce1b1e6d1b3660f386cdb01b9c37360ed39b0d9c6cd81d36c6cd7003c669cd8b91b70e63718d9cd8673621b536a366b1dc19b8ec26ad95a00
  decide +kernel

theorem part_llrlrllrrlrrrllrrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrllrrlrrrllrrlll part_llrlrllrrlrrrllrrllr

theorem part_llrlrllrrlrrrllrrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f387b1e0379c3e380dcd86e70738f1b36c3983e1c6db1b361b36c01b636c399ad98738e71b38d803e71ce07cb9c07d8f07a701f3870f4f380e761bc1d9b1b8dd06d8d9b806b66ce0dd83b3639b0d9e1b381da6cd86e8dd800db361e6c1e38f61b8ec36703d8787b0d9b1b3706e3b000
  decide +kernel

theorem part_llrlrllrrlrrrllrrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrllrrlrrrllrrll part_llrlrllrrlrrrllrrlr
