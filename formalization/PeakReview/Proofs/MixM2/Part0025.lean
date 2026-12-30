module

public import PeakReview.Proofs.MixM2.Part0024

/-! Mixed root 2, leaves 440637 through 458023 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlllllrrlllr : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b38d9b0d9b1b360da2d9ac6b35a14d731ccd670716d35b0a359b1d9b0ec32e9d14ecc766c15d3b0a1ad35a3b1997329d9b0ec38bac74506d85acd95a72b435a6ad3656829b38e9d15ce29ab9435a6b1e63b30cba7614dd15ce2838b66acd46ce569ab050dc9b1cb4d8736372371ad06b4d9ac16b34d9a35a6c6cd0cc6ccd9b0d9b1ad35a0e6c2d9b1acd68646cd68e71accd50d9ac766c0d9ac35a6cd5a1b34e8635a6b4766c3b0e2e9d14ec7661974ec286ad35a3b1c76386cdc1d38e9c346c1b36a1acd95a72b435a6cd8b530c3983ac366b456a72b1b6c2b37151acd8d66b0ad94e6b15a8d6b46cc5c9b636a2d184
  decide +kernel

theorem part_llrlllllrrlll : start.l.l.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlllllrrllll part_llrlllllrrlllr

theorem part_llrlllllrrllr : start.l.l.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e8f135b1ccd984dce88d731ccd9c1b626b358da69b32273a39369ad443cc6b9c1b3709ccda6d0d9c6d368391e8db44d6c6cd9861b38d9b0d9b1b360d69cda0b66c72cd1b3635a6b0718d6c733661ad685ad8d66b0c83566b4b590e9b5169ac6d35a2b539586b4d9ac2b6537158d9ac6cd6856ca735a2b506359ac6adc4f161add136c58f4717368a6ae50755a1acd68d669cad3508
  decide +kernel

theorem part_llrlllllrrll : start.l.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlllllrrlll part_llrlllllrrllr

theorem part_llrlllllrrlr : start.l.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6dc4d8f16cd689b90dd35b09b91d35a34d6c6cd84e5cd8833669cad1cb34d959a84e66b31accd69c16b56a235b1ae616b4d689ba2da47335a9ad0da71ba2e535a8336d4535a6b5a61721ccd9c399b4e0d366a6cb644da6b619b4d688d9b1d8f4c2e7453c5b886cd8ecc766d05763b0a74ec2b9d14196cd568d9cad3560a73359c399cae535a0cb6a6b568505aad354e566a9cab5426b3395a6c3c5726b1d35cc2b94d5a82dab510
  decide +kernel

theorem part_llrlllllrrl : start.l.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlllllrrll part_llrlllllrrlr

theorem part_llrlllllrrrlll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x779374e04f85d3e9d08e5ce2f46e23a1ccf4f05ceb0e9d0e71ce0d03a7a80fd0bc5e3b523d016f22ebf1217bcc3e0df0f103cbe441d722edd68ed03d0399d3a3a9d9683a9d686e0cdb11e333ac79a1d99b23b33581d5a3b343a741e8ea76643a9d46e81b301d3f2206cd70e9ad1c8d8f27e4706b58d9cacd0c6ad5a359cad350e31b358f450f1ad35a872d98e66cc370d6874da3d191cba7874f48e9d609f20e5cea743b4e8766d0758ecd06c3d1e8e9d083673a2b53561ace9d1726e8b1a0d69d3ab0cce5395a1ad353acd476686e1b89d3ac8e391b341d36b20f91b536b21ad58d6b34d0e0e980
  decide +kernel

theorem part_llrlllllrrrllrlllll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x73398e6730dd271b386d5a9a38dc9c1ab54359b34e66c30
  decide +kernel

theorem part_llrlllllrrrllrllllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1cdd986d60f1d6db0ec07e383d33b1d8036ea1d6b9c74e00d69ad1ec713b23674e89ae41ce398f32e71356a03b361d1ad9cc361d68cdad461db61b61ce0f53a30eb698d6d360d879d10799b0e8eb34743b8dc36c9b839c73839c7386c06ad399aa3669d40ee6471bc7a0ed87c1d9a3b81b360f387cc1f1c3b3c0eb361d9a6c1b01b68f90fc706ce99d3a06e9e0ee1e1d9a3b073806acd8eb4761b1a74e8b1d98ecd60e339d143669ad1d8e3b1e0d9c39c73863659b01cd8ce4d993d19a8ecd879c1d3a1d3a38753a38d91d669b0dce35a0e9d60d98e9d619a0e66b466d6a31ce2cd991ec743d83b2783a786c36cc9b646e1ce89d3a363640d9aad51ace716680
  decide +kernel

theorem part_llrlllllrrrllrllll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlllllrrrllrlllll part_llrlllllrrrllrllllr

theorem part_llrlllllrrrllrlllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6be731b07b80e7b38e700d9b26e4733364dc5a1ccd66c8d99ce26cce41b4e398d9b271cc0dae636c1cd9b0db0d9b1b41e743731ae61b360738dc35acd60e69b4761b8ed06da83731ae61b389b3354d9d1ad0e41d9b0ecdc0db19b361cd68e6b60d9b035d9a1d9c6c3ac1ce3635b0d7336399a1b806d8b64d635a68d9c66c9b2e47938d606ad63c3366359b1da19b330d669b340f17c46d38d9b18da9b472cd8d06f468e3c6c9ad366c331cf143e1d36c391b1d368d9b0d9ac6cd618f1d3688e60d9ac6b35860
  decide +kernel

theorem part_llrlllllrrrllrlll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlllllrrrllrllll part_llrlllllrrrllrlllr

theorem part_llrlllllrrrllrllrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e2f91e4f30ec76611f03e17c8f6740ee3876781d9b0ecd358383e47c8ec7661035a764eb233937161acd3b34766b06726e29d3ac2ce506cd366c0d9b1d63b3433936539d469a87a335368eb34d8766ad073a87273ac3347663ad358363365074dab41c8
  decide +kernel

theorem part_llrlllllrrrllrllrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e39ad36683e0dad9b0dd06bc6c39e60ecd1d9a1b07b30ed9b40ed8e1d9b81d9a3b34d60e0399cd9ad0736b535a07e3839cce9d036d9b0de41db0f83b3479839b00d6c59cb1d63d0d8e713ad27591c6e21b362e4db163d63a19e31d8ec39d0d366606cd6366b035a733471b49ce8ce47668ecd0e9d0dc639c71a3b34d87669b341b1b89ba33072d5b30d8dad4635a9ccd1c9b3239b635b30d873647668f383a7439d18e9d19c81ad5a359ab541ccd399b08
  decide +kernel

theorem part_llrlllllrrrllrllrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlllllrrrllrllrll part_llrlllllrrrllrllrlr

theorem part_llrlllllrrrllrllrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ec4df4da0f380dc9b1e2e536873714da39b45b26b4683e1ce8e478e87a36b135a6cd6198ec6e2876c6b98396d31ccda6d06ad9a237a390e5cc7339c1b34da31b335a366c6cd0e347a36b135a6cd61981ad358d969a6b34356a0f91b358d66ac1ce3670f1c78dc5368359ad10
  decide +kernel

theorem part_llrlllllrrrllrllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlllllrrrllrllrl part_llrlllllrrrllrllrr

theorem part_llrlllllrrrllrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlllllrrrllrlll part_llrlllllrrrllrllr

theorem part_llrlllllrrrllrlrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x75ed8e0fb1b601be70f3803f417e71ce03e037c33ce16ed67303679a7340e67cd83e0eb4761d3a06e63743b6387b1b06b664d6cd2037b0f34e606d6e9c0e71f1c3e0db26d9001fe9b07c03fb071f83f003fb30f00f31e707b079d1ce3a0f6d03e19ed98d683db1b01eb43e60f647ac074e8e7473a81e4f0f38d35a3c9ad07b31e36380f4d8e1ec7330759a68f4d580d9ce03ce99d307c738e81ccf6c6c3b307b670d99a03d87cc1ec3d81ec3d60f47b300f4c7b1c1d3730dac9b6641ce8d9b000
  decide +kernel

theorem part_llrlllllrrrllrlrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6f69b606397ae70d9ce03e9b600f23fd8e0fb007f83ec0fd83e007fb1b07d801f19d383e60f3a36741db3907d0cf3a3a707b63603b361ec1d9a3d03a746e3703f3831f607669ad1e364d683d98da6c6c0769b1d30dd39983aad47a6b01b36079c756cc0f3a39c740e6b4798f30e9d1b5a36ad01f0cf69ac1ed8d80f61ec1e8f40e9d1b8e74007e17c780bf87c1bec1e01d7c40f19ce9f282eb561e99b38b50753ab4d071f50e71077ac379a07a0f3a19da70ecd367183cda1ecc6ce303acd475a1e6c8f340d9b0e9d874ece3341d33ab4750600
  decide +kernel

theorem part_llrlllllrrrllrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlllllrrrllrlrl part_llrlllllrrrllrlrr

theorem part_llrlllllrrrllrl : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlllllrrrllrll part_llrlllllrrrllrlr

theorem part_llrlllllrrrllrr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e35ce1f0bb1c0fa0dbe61f03d3cc074de70ee1f007cc78f03f183729cc78e3a7433b361d874e1b0f27a1d93ac87698ecda0dd08735368f4e1d8b631ce39c2ecd8761d386c01e4fa7982399cf43a791cec23c741ce3e63d81e1d8ec2ea7644e9d1ce200d9ec3e0e747383c7c1de1ce3406f26b9c073e70370db3a6b4339c73358e1ce36700fce1c3e81adbd1c07cc70f98371a74738e70bb361d873863c74e1763b30dc21ad3c68d9d38733b1c1d8e363b1c7381cc00
  decide +kernel

theorem part_llrlllllrrrllr : start.l.l.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlllllrrrllrl part_llrlllllrrrllrr

theorem part_llrlllllrrrll : start.l.l.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlllllrrrlll part_llrlllllrrrllr

theorem part_llrlllllrrrlr : start.l.l.r.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e5e42dcf1c7873b0e701d7903c974ec2f9876827c8f35a0e3c9b358d99b2c1cb670e71e365360d5a9ab5076358e9e4703b1e61f84d6a9ad5a078ec1ec2fb0f0369b1b4b51b4da365b266c8367871cd8e6d1c361bb0d8e67386d8db0dc1e37181acd6359acd072d3968c36b535ac1ae98e5b4c39ad400e5f0e1e70bc5da6b50c0
  decide +kernel

theorem part_llrlllllrrrl : start.l.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlllllrrrll part_llrlllllrrrlr

theorem part_llrlllllrrrrll : start.l.l.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1fa6d08e678b961dc6339e16cda8cb940
  decide +kernel

theorem part_llrlllllrrrrlrll : start.l.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb8e71d0e5cc72d9c1b43a7478c3e26f47a3750706b355a35a6cad486b4e55a3669d3a8b394d0e47c8da36a6b5a10fc46ccd68da71b4d81ce3726c371c7636c4da0d6ad11ace6743a72e61c872f27a1e4ece0ec758476ea03dc1c73b4e1d9b40f34d8799b41d68eb360c3c9e8793ce0ec75840d669cea2d36589cb34d3ad276519c9d4eb22d1a0d669d63ad0b4e53a9d919a1cda334d8eb34766b06c69b8b1d63acd438ce506da1b48f27dd41c1acd6935a6e2cd21acd5a4d9a73a8cd34d0e40
  decide +kernel

theorem part_llrlllllrrrrlrlr : start.l.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e4f17cbd109cdd30f0ec5ba72e986d463c03d0e5fc185fc3c3e1f00f43df0f06fb07c01fb09f87b003afa4176ee1e681d3e901e33b1de187665a8ecd8d8d618758eb4d4374386ea75a0dd1c43e36878799b83b8e60f33996a1ec6cd340ecd686e6cc1d63b40d9b0e9f18765a3ce363618758eb4d0e750e00e9eb4477a1397374c63b400
  decide +kernel

theorem part_llrlllllrrrrlrl : start.l.l.r.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlllllrrrrlrll part_llrlllllrrrrlrlr

theorem part_llrlllllrrrrlrr : start.l.l.r.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1afc46b99c3978dd1a3607d03d1e85fa13f31d9c0f80e71e8e9d43c9e61ba23a71e8d06e38e379c3d981f41b5b136d348ec9d644e76a1cea2037935ce68e00
  decide +kernel

theorem part_llrlllllrrrrlr : start.l.l.r.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlllllrrrrlrl part_llrlllllrrrrlrr

theorem part_llrlllllrrrrl : start.l.l.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlllllrrrrll part_llrlllllrrrrlr

theorem part_llrlllllrrrrr : start.l.l.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x79c2f85d9ab50e0f7079c1e8f42e9ad3668d9b1b3560766d00f2790
  decide +kernel

theorem part_llrlllllrrrr : start.l.l.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlllllrrrrl part_llrlllllrrrrr

theorem part_llrlllllrrr : start.l.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlllllrrrl part_llrlllllrrrr

theorem part_llrlllllrr : start.l.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlllllrrl part_llrlllllrrr

theorem part_llrlllllr : start.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlllllrl part_llrlllllrr

theorem part_llrlllll : start.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l (by decide +kernel) part_llrllllll part_llrlllllr

theorem part_llrllllr : start.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d98d6ce0eac3a75139d163c9bce861cb3a8d99dc581e6c1b356a35b0d9b10d66cd86ccd9b06cd3568d696cd887668d6cd83ad0798db38359ab5a437511e2f1b3587c0f4e871d3730ee0f1cd603669d9b1c721b363a7a16cda39b439b4603a7c46b8d6750356972b49b3634f172586cd65a1ad36696aa366d00d9a77153738e348dc39c4c6ea2cd35738e70dc4c6b39c738738e1a874ee2c873a8f0768a0d99aec51b34f85b355a3a3b441d4d5e2a0
  decide +kernel

theorem part_llrllll : start.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l (by decide +kernel) part_llrlllll part_llrllllr

theorem part_llrlllr : start.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e8b363ce1e1d8a3a7985c9ac7a359b3a0f4e8366c5d8836e2a6ae7545c90d5b1b331ce0f46bb05f23d1ab966a0ee81f88d6c6e3c983e83dd09e2eb98d9b30781d37a3e474d6b039c0d9a7a2cd1cda4dc63a6b6619c9b01b59b301ad359ac2ce536b3515a8d99b346cd8f166c1726b4d6c2c6ad3568db166a6d2cd42d356b3585072e4dab434d365ad1b33669a1c5e8a3671bc98d86b4d4d69ab41ab65a27938c73d1363c9b661b58729b0e73686b5356b0c6d1adb270d9f43968dc835aa6b395a435ad193e471ca0d572b4d50e4d6a6ad6190e86b358e578a35a9ab510
  decide +kernel

theorem part_llrlll : start.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l (by decide +kernel) part_llrllll part_llrlllr

theorem part_llrllrlll : start.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d98d699ad3a1ad3a35a9d035ad35a0e99ab466b4d4d5a68d725b273a2b5906acead5035a5aa6cb9365c8d9b16b21b56a6ad41cae4e656a35359a983666cc6b35a3566b41b35a875a3b06ccd98d5a9ad1e2b535a0d6a6ad50eb461ad4d68d5e8a6b4399b16e9c38d88d726bc4cdb45b6261d56a83a5ad2732d991b35a8369b615b5a29cad46b4e99ad0ada6ad6614e95a874cd9cc6ce7037a0d62e5a6b466d3568d56e3286b39ab506a472e4ced17626369b3591b361b16b5a63665aa39b513b51e823ac1ad2d6936996b4d2369aad500
  decide +kernel

theorem part_llrllrllrlllll : start.l.l.r.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b6366cc2e7464db45cd623666ad4d86af45ce274685ada635b8b4e83c26b4d9acc2da6b510d99ac6b399b05b4d730d9b426b6399acc2da6b511ccd3a76617389cdd11e2ce50d7271ab47670ecd60bb1b5ac13a751e4ece08e746e1ce8f04399d38bc64e6e21ad33c75a1d3a39c1d3cc8e611b356a35a6b3620d666ae535a1ad35a3a794674ea26b911ae98d6ea3388db502356a6b1cb352d5a90
  decide +kernel

theorem part_llrllrllrllllr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b39c3673a0b666cd86cd8d61369b616b4d9ad308d9ac6cadd14d5a86d4e399d3b416a73c285b2f1789c4d999d3b30b9c4e5e88d5a09acd698e9c72b642d9acc6b36356a6b410d6c696b399b0d6c74e398274cb99ace86ce9d0474d3a68ec65a74cc8cd699d670eb439d0b745d3b086dc2e8db46753a8ec741d4ced1d046b4d65b2365a9ad358839726cad466b64f47a16728e5a6b1d33b1d0de835a208d59a9aad46ad35a2d66b10
  decide +kernel

theorem part_llrllrllrllll : start.l.l.r.l.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llrllrllrlllll part_llrllrllrllllr

theorem part_llrllrllrlllrll : start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d8ad3b15a3a569d8ac3671ad35a1726cd8d69ad0b9173362d3671b2d51688
  decide +kernel

theorem part_llrllrllrlllrlrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6f18d6d9835a6b46cd8d9ac0cd79c3c1e336741ad366c366c6cd604d9c6cd86cd8f19ad05e4d6e4e0d6c6cd68239b987386d36366c6cc3669d381ad1b6e0d9b0d9b0d66b1b3635a1b334e7031e3363cc71e326e8f29da41ccb64e9d45ce20e69c6b35873339c732399d4ea339c40cf2674e39ce139d1e63b08734e8dc9d38e73841ad3656a6e2b50d9b1aad4e74572810
  decide +kernel

theorem part_llrllrllrlllrlrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4da366c4d9b178cd88de31ada706d366c1366d31b4cd9c46d4d6b08f19b1e63b0e9b0dd1e64ec839c6e1ce8e06e6c3c35a3999ce3a6c1b39c5b205dc33b3871ce709d3cc39d8439a7c1b3b3871b9c20d69ab4e561ad3569b2b5026ce39d45d3cc89cbd10da6c74f30ecc784dcea0e7169ce2d02d73a39c4fa81d33cc9d6473a3709e8e7106d68d9acd410
  decide +kernel

theorem part_llrllrllrlllrlr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.r (by decide +kernel) part_llrllrllrlllrlrl part_llrllrllrlllrlrr

theorem part_llrllrllrlllrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.l (by decide +kernel) part_llrllrllrlllrll part_llrllrllrlllrlr

theorem part_llrllrllrlllrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdb0ad4d9b615a8db2569b3662b50e65b62732db445b2cba4da5975888
  decide +kernel

theorem part_llrllrllrlllrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b398d8b99b4f06ce741ce359ad0d9ce8135b196ce3699ad0d9b1d4e8e9d023a71b98673a36a31b36e0d9ccc36c70d66b1b356a1b35a3a067538ea3996c9d8cb6433726732f1e84ea751d98f35821ad937235a5ccf47821ad358d95a9ce2b9435a6b46ad2d99b2408
  decide +kernel

theorem part_llrllrllrlllrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738da6c399d4e82d67334733639c9c6b413996ce26cb9c46ccd9b0d9b1ad3608dc5b89cb91b64d8e70db26c7383b389b646c766c4db3623701ab6718d73a30dd8ce646e673105b70ce9b1d8e274ed30ece1d9b0439c69b706e4e9b1d8ec20d69ab4e5686b358d5a6e2b5026d3c63a9d471e64ece231b368e7510de26d1d4cec761365c8d9d3b09ab40b5a6c753b323b31c4e6e88d5a86e4e363b38766c174dad09cf28f31d9c11ce2e4e716810
  decide +kernel

theorem part_llrllrllrlllrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrllrllrlllrrrl part_llrllrllrlllrrrr

theorem part_llrllrllrlllrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrllrllrlllrrl part_llrllrllrlllrrr

theorem part_llrllrllrlllr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrllrllrlllrl part_llrllrllrlllrr

theorem part_llrllrllrlll : start.l.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrllrllrllll part_llrllrllrlllr
