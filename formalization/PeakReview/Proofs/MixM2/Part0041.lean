module

public import PeakReview.Proofs.MixM2.Part0040

/-! Mixed root 2, leaves 722236 through 739932 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlrrrrlllrl : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3dc786e3700dee3037ce0f81b2f71b83ce00eb9e71b83676368ec6c07976c6c0fc31ed83e0eb635b007ce37037c2ece1d9b001fc780f0fde9d80fd00eed70dcce607ec1b7001fdd9b01fa007636738d68e71b03766c733580e5b399cc39ce07b1d83d8ec0ea66c1f9c1dd380fce0366ccd3671a86ce66ccd40f62e4e96339c6a758e8c87b1d8b93a58c1d5a4db2a03a6ce71b1ce360798d9ce368e71b01de1e0f9b07c1e9b40f16ce6cc3678e07b1d83d9b03a99b000
  decide +kernel

theorem part_llrlrlrlrrrrlllrrll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1dcced9b1b076d36079cce360ed9b1b003fb5a0f6072f6673307b6800f76e1ce66c0fd836e00dccee71b0f38e701e74e361b9c6c003cde38ec78077c81fec39c1db670073798ece007c6ad90f60fa760d9b83b1e07cc6b9c1e9d8366c07b1c6e26ca6e364e50f638ec70d933a71b89b281ae699a366cd34e69839d0798f8f0e0f393361dc6c9ca739303ac75a1b03738d99b341f1ad41de70798d9ce03b738e700f2e4d4cec71d8e1b261e9cb93530366cad9a686cdb28753a83e9d839b0f1e07cc6ce707a760e6c07a761ce86c99b8d9350f638ec70d933a761ce86c981ada668d6cd34da60e7400
  decide +kernel

theorem part_llrlrlrlrrrrlllrrlr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7f1e038edee9d80fc0f4d7339c076ec6e001ff607c01d8d9ce368e71b40dcd9b1ccd6035b399cd0e73981ec72cc3d8ec0da9c1de70dce03f380d9ad8d3671b21b39b1acd03ce33539c6a74e8a1ec738cd5075a4daa80e9ae71b1ce3981d8d9ce35a39c6d01f1e0f9b07c1dac0d6ce6730e73981ec760f63b036a9c00
  decide +kernel

theorem part_llrlrlrlrrrrlllrrl : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrlrrrrlllrrll part_llrlrlrlrrrrlllrrlr

theorem part_llrlrlrlrrrrlllrrr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cbe6d07ce03667cec3706e6e00fc1c6f9c1f00
  decide +kernel

theorem part_llrlrlrlrrrrlllrr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrlrlrrrrlllrrl part_llrlrlrlrrrrlllrrr

theorem part_llrlrlrlrrrrlllr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrlrlrrrrlllrl part_llrlrlrlrrrrlllrr

theorem part_llrlrlrlrrrrlll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrlrlrrrrllll part_llrlrlrlrrrrlllr

theorem part_llrlrlrlrrrrllr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1cf43c786d9c3986e3b0f0dad3636a1b9c03770f17380ec5bce0de7601d8de9c07ce0f0db26d1ccd8e9d84ec71c73a21d8d98db23b1ce273363ac75a101f387740dbd3b03e6380f9c3e81fb1e81ec701b34dd1726d0d9b1d8e3364dd17200d9b3b36360e76d036ccd9b0d66c6b6036766c3b3607666cd8d9cc01af43c78798e61b8ec3ce0db4d6c36a1ce38074f433763b43b1cce0f31b1e70f1e183b1d68ed0798e6c03b16f4e0de37601d9c37c6763c01f8e0f439b26d1ccd8eb475a13b1e1b1d3ac21e36639b23ce1d38c78cdc3ad1d68400
  decide +kernel

theorem part_llrlrlrlrrrrll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrlrrrrlll part_llrlrlrlrrrrllr

theorem part_llrlrlrlrrrrlrlll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7d8718fc16d3568d9ac371b03766c35c3b34d9b06cd8e70c3b1a9b68d99cc43b361d8d6c1d68e7281e718ecd8e7078f42d9ad1b4c6d8d80f879b1ce0f1c7860f667306dd80d99b169ad335a62c6ad46cacda66cc5a36680f38c78f0cd6c1cb9a6b346cd61cd8e60f1d31e8eb461ce3a661e3a639d81ad80
  decide +kernel

theorem part_llrlrlrlrrrrlrllrl : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ada9ad91b3561b68d836c766c399cc61ccd9874e98e706b5a439b671ad81e4f386b9c07b30f9c06b4b64da968d966ca35a6b4b646b36581cccd99b0d9d3139c6d1cd1ad61b3362366c666b3663350ecd875a31cccd9b0d9d318733366c660da0
  decide +kernel

theorem part_llrlrlrlrrrrlrllrr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6eb1b1d96c39b1ce11cd3c6cd8876639b0ec6d40f389e6c7383e16d8d936d1b01e71c3b34738cd6c07cd8e703e06b362d3596b4c58d95a8d5a6b362d1ab5039c6eccd9b01d3d907335a8d99ac73636684e9c6c6cd366c2366c66ccd9b09b34db0b5a90eccd86cd8e70c738d5b23666b1cd8d9a11b6359b1366c66cd359b081e6c6cd87360f31ec37078f606b4d6369b1ad039cce63666ce0733670e71b8d83599ad36035b34d636c6d06d39b2366c36b46d835a1bb0dc359a6b4d8369a6b1cd9363668703ce31f42da6d1ad47368d9a0766c6cd86cd83cc7b0dc1e3d9c06cd358da6c6ad01e71e0f1c786b60d6cd358db1cd06d4e6c8d9b0dcd47360d680da95ca6b46b2d69a2cd6a94d5a80
  decide +kernel

theorem part_llrlrlrlrrrrlrllr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlrrrrlrllrl part_llrlrlrlrrrrlrllrr

theorem part_llrlrlrlrrrrlrll : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlrlrrrrlrlll part_llrlrlrlrrrrlrllr

theorem part_llrlrlrlrrrrlrlr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x79db63607e40ef711f66c07e06d738e70e71ce03f0c7760f839c7386ce700f9c781d7670ecd8003efb3020
  decide +kernel

theorem part_llrlrlrlrrrrlrl : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlrlrrrrlrll part_llrlrlrlrrrrlrlr

theorem part_llrlrlrlrrrrlrr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cdd9b07b36078f06ce3b361dc0ec7361b59b31ad80d9d9b1b3607666cd8d9b003a7a19dd686e1e8f0766c396d383cce7078cd0ec75a6d0798ec00fd987ac187eb0f0c0
  decide +kernel

theorem part_llrlrlrlrrrrlr : start.l.l.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlrrrrlrl part_llrlrlrlrrrrlrr

theorem part_llrlrlrlrrrrl : start.l.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlrrrrll part_llrlrlrlrrrrlr

theorem part_llrlrlrlrrrrrll : start.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1bc4bb1e1d86dc43ce1e707666b1b3635a07c8ead9a07d0bd87c0d9b1b346cd8e5a6c0e71e364d874e3c38db874d6c278d906b543b34d99ac1cb6639c6cd8381cbcd870f3871e9d86d8d6c0f3603b36369b0e66c6cb64da03ce1e707666b1b3636680fa7a07b07e7079e8078d9363745b49cb436c74db09e3646d8d8cd96cd139b45b520738ee839c783a71ad8d9b06ce6399b38386dd0e9ad860f63875b1b3660738ee81cb99b34738e6c0e71b361cdb06ab5a60e9c6b6366b06ce6399b383680e569a9b58b394d5681e2f61e0d9b1b346cd8e5c9b039c78e4d86e3c38dba1d35a31e3906ad6600
  decide +kernel

theorem part_llrlrlrlrrrrrlr : start.l.l.r.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7738f0ec761ce03cbcc0deb9826e3b1d9b1b3366c0763d3a06cecd83b38d9b1b3603b1d9b1b3366c0076e3c3b1e706e00
  decide +kernel

theorem part_llrlrlrlrrrrrl : start.l.l.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrlrrrrrll part_llrlrlrlrrrrrlr

theorem part_llrlrlrlrrrrrrlll : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7ad9b03e83d8f4e0f63b0760eb46b61d5b343ce1e183ce1e70f381d66c3b1ad803ce3b36367380f479d01bad9b07638ece6399b3801ee87878c76a3cc79c13c74ec21ec760ee0f3a1e0eccd69a1e70f0e1b5a8f31e6c100f4ecd0e9d83d1e81f42ec729ce2e35a6c6b11b53656c87639b28e6d406eb6361cb56cc1e9ad83b1c6d07666c36670e5ab661b39c39d821d3b360ecd8d872d99b340e9d8766c6c3719c03f1e07e70f3806ecdb0e703cd8dc1e3366c6b46cd8d9b007e3c0e76c7361ce01ccd9b0e6c2d65ad344d9b1b36616d48d69a6b1726ab5a62c39c5b1b34d8d989ccd9b0e6c33599ad3446ccb5a4d69b1b317200
  decide +kernel

theorem part_llrlrlrlrrrrrrllrl : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1bb386b5a87a6d83a71c1d639635ad46cd8dc21d3ad0ecd872d6c83a71d68d9603f1c3e8f601ecd8e703ce37078cd9b1ad1b36366807e3c0f66c7380736370b56b3135b1b3616d23666c5a6b64b0d71ad3627339a39b0b55ad3446ab64da69b1680d9d8f46363a71c6b6366c2737443d36c1d8e368763d1872d5b236731ce13a71b1ad8d9cc207d8f303f03ae6399ce079c3d8366a6ccd681e9d83b1e61ab6603f3879c07d8f301e71b83c66cd8d68d9b1b340eb98e67381e70f38366a6ccd68039b45a6cb1cad46b6366b0b6a4e6d85a356b3166d280
  decide +kernel

theorem part_llrlrlrlrrrrrrllrr : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e71db1ce607a3ba03aed8dc0e71d6c6ce600f70f0f18ed1d8ec273a7610f38761dc3c1d5b30f1c4ed1d8f3080fc387d1dd07c0766c6d936878cd8e74ec26d900
  decide +kernel

theorem part_llrlrlrlrrrrrrllr : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrrrrrrllrl part_llrlrlrlrrrrrrllrr

theorem part_llrlrlrlrrrrrrll : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrlrlrrrrrrlll part_llrlrlrlrrrrrrllr

theorem part_llrlrlrlrrrrrrlr : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrlrlrrrrrrl : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrlrlrrrrrrll part_llrlrlrlrrrrrrlr

theorem part_llrlrlrlrrrrrrr : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73d8dd9839c0eeb61dc1b6c1d8ed983ad877400e7b31bce381d3d00
  decide +kernel

theorem part_llrlrlrlrrrrrr : start.l.l.r.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrlrlrrrrrrl part_llrlrlrlrrrrrrr

theorem part_llrlrlrlrrrrr : start.l.l.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrlrrrrrl part_llrlrlrlrrrrrr

theorem part_llrlrlrlrrrr : start.l.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrlrrrrl part_llrlrlrlrrrrr

theorem part_llrlrlrlrrr : start.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrlrrrl part_llrlrlrlrrrr

theorem part_llrlrlrlrr : start.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlrrl part_llrlrlrlrrr

theorem part_llrlrlrlr : start.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrl part_llrlrlrlrr

theorem part_llrlrlrl : start.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrll part_llrlrlrlr

theorem part_llrlrlrrl : start.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cad9b8c37166cd82eb476684f31d9c16e88f16db1ae60f07a7433a7473339c61e9ae601b39c63ad8b90d9b1d9b51c6b62074f88d666e333ca06cd68e8d9b10e719c9b361ce36371366c1d1b966c35b8b3609b670d5b3c60ba9d6847cc6b983b83cc6b986ce3361e359ccc0eb9c367381e9d81ae70d9ce0eb4d6c0e9d8733360366c7a2db26ae6646b61b36a381e3363ce1ec1d3ce06ad9b464f19738d9b0dc235672cb950da9b646cd8037a7431cb9ae63587701b398eb62e436738c766c71b880d5a9cb2d646cd86cd68d6c039669e716e24d5ce3639c48dc39e5449d4eb0b4e58d69cf0e70e71b09b34f947ce33641ce1cf0e7074a1ceca879c5c935738d8e71237060
  decide +kernel

theorem part_llrlrlrrrl : start.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d5a395ba8b3960b64e75a16366c738e70e71ce0da51b3639c738738e706ce558b69075b24d5b8b9c486b4e71ce1ce3613669ce39c39c738350e765418e71c7275a3b360b64dd45a1ce39c3718ecd8766c1758ecd09d9a3b342dd44175395cb3426e59a35d3a2e4d82dd4476a8ce639c73d0738e706cb92e54e71b86c5b38a368d59b4b4b5183ad35366c6c87a1d5b3431e8f0e70e71b16ca6c6cd86cd8e3692d9693671b361b385ad368d235ab00d9a7339c36c26cd8e71b1a8366c78f5c839c3d1ee2e41ce0d6c5c878cd8f65ce381ece39c6c078f07ce3639c43e71ce1ce36039ea072acd6c5c972a3a35ac41b9c5b24d69ce370e71c20d6c5d20
  decide +kernel

theorem part_llrlrlrrrrlll : start.l.l.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b1c2d9a6c6cd8c4d9b1b1b363616cd8d6708d65a6b2d90d9b1725b4b49b3638db12d9b19b491acd5a0
  decide +kernel

theorem part_llrlrlrrrrllrll : start.l.l.r.l.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d66b1acd60ed0ed863d87b074f6079c3b82d9b1b361cd8d6c139ce1e7066cd8d9b0d9b1b3608d6c5c972c9b36368d6c62d6c66d243c65b8da3989e70f0b9b1b361b8da11acda596a80eb358d99ac1d69ad075a6b43c1ec79c0f61f8c0e71ce1b8e6c1a6cd8d9b0d9b1b360d1ce366c39c6cd834d9b1b361b36369b41a1b36366c366c6d0b66d46d1b3631366c6cd86cd8d9b05b64da366b0da6d46d08766c3ce0b66c6cd8738d9b04e6cd879c16cd8d9b0d9b1b3608d9b19b496d2d26cd8db0d9b1c2d9b1c6d8900
  decide +kernel

theorem part_llrlrlrrrrllrlr : start.l.l.r.l.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d3b0e71b361ce3a0f33670e66ce039c6cdc61b38d9b0766c6cd86cd8d9b01ccd9c399b3383acd6359ac03d8c79e06ce3b0d9b1d81ce8e71b361ce381b338d9b0d9cc760ecd8d6c9b4369b1ad93680e71b361ce366c1d9b1b361b36366c00
  decide +kernel

theorem part_llrlrlrrrrllrl : start.l.l.r.l.r.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrlrrrrllrll part_llrlrlrrrrllrlr

theorem part_llrlrlrrrrllrrl : start.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x766c6cb64d9686cd8d97326cb640ecd35a366c72cd03b36366c366c6cd81d59acd603ce1e3c1b9c738365a366c6cd8d9b06b0de386ccd1ad9b0d6839c738738e705b3635b0da6c6d09ce39c39c7383366c6cd86cd8d6c10f3879c1a6cd8d9b0d9b1b3609b39e0d9ce0d8d9b1b361b36366c1b06cd8d6c366c70b66c71ad89366c6cd86cd8d6c16d368d68d9b46c203b3636a6ad90d9b1b3681d9b1ab3586cd8d9b01d9b1acd86cd8d66c0eccd63669b340798e9b33475a1d63a1ce39c363666cd18e61af1c39c738363666cd86cd8d9b06c366ce1b1b2d9b0d8366c6cd86cd8d9b05b4d8d9b0db26d1ad826cd8d9b0d9b1b360d366c6d361b36366c100
  decide +kernel

theorem part_llrlrlrrrrllrrr : start.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad9c3b19b38366c766c6cd86cd8d9b01b363b36366c366c6cd803e70f079dc0738cd8eb0d9b8c766680d9cd8c75ac6b3606e3b35b01da9bb1c46d4e65d368e7086cdcc8d9b540738ce6366c39c66e31b360ed93639c5acd9b09cb710dce26d1b2d9b1b1365b36200ec9b1ce1b363b34d9b0d9b1b36036759acd6806b9c399b38366c766c6c6cc1b363b363636601b3c33b636366c0d9ce31d9a1b363ad076c9b646d94d5b33621b36a366d400
  decide +kernel

theorem part_llrlrlrrrrllrr : start.l.l.r.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrlrrrrllrrl part_llrlrlrrrrllrrr

theorem part_llrlrlrrrrllr : start.l.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlrrrrllrl part_llrlrlrrrrllrr

theorem part_llrlrlrrrrll : start.l.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrrrrlll part_llrlrlrrrrllr

theorem part_llrlrlrrrrlr : start.l.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd336698d6a6cd4359b31cd83b1f3879c0ee70f3809cf631f3870436699b3631b364d66c86ccd66366b41d8ee70dce07738e7018ec7ce1d83e70ee020d9b30e6c738738e70766c3b360bb361d9b04ecd8766c17668ecd821ad35a8e6c39c7383b361d9b05d9b0ecd82766c3b360bb361d9b041d0e6c738738e706e9d1361b358e70e71ce0e763cc26f106b661ce334ecd1d9a174eb09d3a2e439c6c6c9d9b0ecd82eb1d984ec7585ba208
  decide +kernel

theorem part_llrlrlrrrrl : start.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrrrrll part_llrlrlrrrrlr

theorem part_llrlrlrrrrrll : start.l.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8cda4b69724d9b1b1b3625b3633692366b0d56a6cb2d646b60
  decide +kernel

theorem part_llrlrlrrrrrlrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x75ce1ccd9c0f4f3035ce1e3399c1b363361d3cc3999b38c0f1ce3670e71b36075ce1ae701dc33719c39e1ce33983b34d68d9a6cd03731ae706ce33700f19b1db26ad646b61b36a381d5b350cf18f85e32dc71a4ee1e173635b0dc708d9cab436c9ab9646b600
  decide +kernel

theorem part_llrlrlrrrrrlrrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d69a9b34d683c3ad66a18d79c3b82d9b1b361cd8da13ce1e705b36366c366c6cd82365c96a9ce3364b69690f196ce349dc3c2e6c6b46e3846ce5580ecd8d668d9b1b2d3581d5ad341d9a6b46cd36683c1e3c39e83ce1e7066cd8d9b0d9b1b3609e70f38358d9b1b361b36366c18738d8e71c2d6c66d24e71ce1ce3616cd8da366c70879c3b82d9b1b361cd8d6c13ce1e705b36366c366c6cd8236c5c972a6cd8e35b12da5c900
  decide +kernel

theorem part_llrlrlrrrrrlrrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7b18f9c3c0dc671b361ce3398d9b039d1ce366c39c6cd80d99c6ce6c61d38ce6366c1d9b1b361b4d8e5a6c0770f0dc6730e79c1cd8ce7183ad35a3669ad00f9c3b81af361e701ce339c63b36363660d9ce31d9b1b361b363601d8f630e71b361b338ec0738cdc63761b0e6c6738c6ec3703b64dc8dc5b526cb64374e26dd11ccb666c4e716b662039c6ce7186cce366c1d9b1acd86d36365c9b400
  decide +kernel

theorem part_llrlrlrrrrrlrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrlrrrrrlrrl part_llrlrlrrrrrlrrr

theorem part_llrlrlrrrrrlr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlrrrrrlrl part_llrlrlrrrrrlrr

theorem part_llrlrlrrrrrl : start.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrrrrrll part_llrlrlrrrrrlr

theorem part_llrlrlrrrrrr : start.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b33598d9b4366c73839e63d8e09b9d10d666b31ad35a86b358e70763e70ec1f3879c04e763cc20e8e71b1ce2766c3b360ba9d684ecd1d9b05b21ce39c39c6c3b361d9b05d9a3b3609d9b0ecd82ea75a104e71ce1ce31b361ce39c39c6c369b05aba9d61672c3659d98ecd0b7139d1608
  decide +kernel

theorem part_llrlrlrrrrr : start.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrrrrrl part_llrlrlrrrrrr

theorem part_llrlrlrrrr : start.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrrrrl part_llrlrlrrrrr

theorem part_llrlrlrrr : start.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrrrl part_llrlrlrrrr

theorem part_llrlrlrr : start.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrl part_llrlrlrrr

theorem part_llrlrlr : start.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r (by decide +kernel) part_llrlrlrl part_llrlrlrr

theorem part_llrlrl : start.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l (by decide +kernel) part_llrlrll part_llrlrlr

theorem part_llrlrrlllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b396696acd235a366c70f319cc366cd2d9a45b362763343a746c6cd8d86ce705b362d9b18d9b19b309d38d8d6c9ae711ad0d9b1cea360b9672c66b4dc5a31acd5a36366cb46846ae51b34d9a3664b65b26cb644d9b2e646b46cd5a8d9ac1b35a35b0e9b05b365a3366ad46366b1a6cd8d8235a1b634d731b0e66c9ac6da3366c6c399cc0d366c6e84e66c66ce6399b069a86cb671365b22e5ca6b513665ac9b362d9a45ab5365ac88b56c9b2d916b4d626b4b66ad135a5b3622d6b49ab5a444d69ac6ccb6713665b306d36356c9ab641b1a9b2d9365a35a9ad0cc0
  decide +kernel
