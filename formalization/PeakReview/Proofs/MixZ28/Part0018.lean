module

public import PeakReview.Proofs.MixZ28.Part0017

/-! Mixed root zero, proposed leaf ranks 26063984 through 26086388. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrrrrllrrrlllrrrrrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d96e361f43ea0d8f3661e6c87c3e039b46d68dcc1b8dd06e9c6c35b4da3660db46dcc00ecb9e1b0f687b06c79c8ed0f87a06d9b0e738369ae35c1cda7039d8763b0369b4db0d96b06b4d98d9ad872d981ce6cd83a7366d000
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrrrlrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x765cc9ce9b343e4d0ed721dd036727303ce370d87c3b339c7075b303e1d9b1e3c360eb60378c6f4703d879c71ce0e9ad36078f38e70da1cd981f0ec75b03c75a3ae00dc66c6c9ad3636986cd8e6c34d99b361b36360738e36371c3667235d26b91b4d686c9b38da36c701b58e9b3360d99b31b1ae6366ce035b3361b4d9c1b4d8dc9b83670d6b1b3368072b53665b28d56e38b9436ca6ce2d9b1b1b21b5366c6c5b33400
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrrrlrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x765e3c2768dad8da60e9b59c83d9b6076b5c036d47475a3a80f331e3ad1da0f8799cc3b90369b90f56c1d63a6ce366c07ac3e3361d366c6d807c37683e873ad980365ccd9b0e71b06cb5b31b06b4d3666b46b638399b173366c366c073a6b60d96d3836c79366e06b4cda6b601ad99a3b3636235729cadb1c6836ccd8d91ab666b61a1b671c8d65b38da36400
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrrrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrrrrlrrrl part_lrlrrrrllrrrlllrrrrrlrrrr

theorem part_lrlrrrrllrrrlllrrrrrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrrrrlrrl part_lrlrrrrllrrrlllrrrrrlrrr

theorem part_lrlrrrrllrrrlllrrrrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrrrrlrl part_lrlrrrrllrrrlllrrrrrlrr

theorem part_lrlrrrrllrrrlllrrrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrrrrll part_lrlrrrrllrrrlllrrrrrlr

theorem part_lrlrrrrllrrrlllrrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrrrrl part_lrlrrrrllrrrlllrrrrrr

theorem part_lrlrrrrllrrrlllrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrrrl part_lrlrrrrllrrrlllrrrrr

theorem part_lrlrrrrllrrrlllrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrrl part_lrlrrrrllrrrlllrrrr

theorem part_lrlrrrrllrrrlllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrl part_lrlrrrrllrrrlllrrr

theorem part_lrlrrrrllrrrlllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lrlrrrrllrrrlllrl part_lrlrrrrllrrrlllrr

theorem part_lrlrrrrllrrrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_lrlrrrrllrrrllll part_lrlrrrrllrrrlllr

theorem part_lrlrrrrllrrrllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b8dc2cd5d29e51ae4d6839c7619a764d3b331e43a9a7663c83b476a1d8ed40d83c659b535a8e9c1d9b18d3a69d93c8734e9c1cea39d0703999b362c6cce7160
  decide +kernel

theorem part_lrlrrrrllrrrllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7eb90f5cf0829e573347a38eb470da1dc2bb1e1cc3ae471d726cd690ee81b3c700f3a36367239c731ccd8e680eec78731a375a3b43b1e0e66075a678cf1c36601f7178e21f38b9c414f9e14ed3636703b34dc68d8e71d8c738eb61c1b93c7301d9ad35a03e38a75c9ae46cd81de1e31bb0d874de21ce3b361e0e7475c3b03c74e1e3a7803ab5356a359ad1ab5a00eb718765ce0f60765cf8360ed38d9b076b4da00de99d3872e986cd83b38c1bd38e9c3a71d38366c1d9b181dc71b360f330f8f0e78366c1da6c6c007b2b661d95b6307ac3d99b01cf43703ea76873b5a41ecc3e41eb0f671a0e7c0079c73863d9b183ce370c7b36300
  decide +kernel

theorem part_lrlrrrrllrrrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_lrlrrrrllrrrllrl part_lrlrrrrllrrrllrr

theorem part_lrlrrrrllrrrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l (by decide +kernel) part_lrlrrrrllrrrlll part_lrlrrrrllrrrllr

theorem part_lrlrrrrllrrrlrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1aec6c8dc35a639c63966b46b38738cd8e5a39726b41c6b4d8d99ac6b4d68386ad699a2d6cc7443b33646b8c79c6c6c8eb8e07663e38d81d4bb470d873634766e46d1ad4da0dc6369b1b361a3ba3b18e747973830e7278e435d26bc91cba6073b0dc1b56cb0dad43b54756a83660f2e61cd8d86cd8d9b0d9877871b6383b476873c0ed476875a8ed0738d80ecc5b32766b46c34e786e11d98b9b1c4ed38d86c9d8ed439c20e6d51c0
  decide +kernel

theorem part_lrlrrrrllrrrlrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d2e786c4eb4c766b46c23b319da6c6c350d7626ba4398d699a72dc4d68d69172e4da3693716ba31cb91ae4e831b2dd290f2ec4d63b1d5a87a384ee176278f0d875b23b0eb93599ad887720d6c07ab51d873872d1d5a8ec39c35a6c81ec787319d6a3ad0ec783660f33633b1c78f0681d4ce70769ad46e0b9b1b13ad35a3c969d2f24369b072763b5439c23d2bc968e5a74b90d9b41c9b4da3709bb31792764cee311d633b313ac7479c6c306e8d69ae9039c70ead958756cb41e3b0720ec57ca751ad3a0b94764b53b4e985ce320d90
  decide +kernel

theorem part_lrlrrrrllrrrlrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrlrrrrllrrrlrlll part_lrlrrrrllrrrlrllr

theorem part_lrlrrrrllrrrlrlrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d96cc3b8e36706ba370d746e03b36371b0f1e873878f0e7074ec39e0e9d61d3b003d8cdc707ad8d8e6c6c03b33661d8f0e70d726d1ba07c7c1b1e3d8360dad36366c39749cba474d6807719b8c3e6c6c6cd8039c6c5b31d8ec39c2e71b11ccd2d63b1d876385ccd886ab656a3566ccb6503b646cd8d9b0733670d6c1d97339c3839b46d86da8ed039c69cd8db0738d9c06e66ce0dc9c39e33b1c1b3635cc075cc6e1af1a368366c6cd8366c6cd86cd83b34d9b0d9cc3786c6ed0e706d39a06da8ed43b51da81b368db0d9ad46da83671b3603e46ce366c1b38d9b0d68796e30ed1d8768ec0ec6768ec1ce39c01b2e71ce19b0d96ce62c356ccb46ae66c580
  decide +kernel

theorem part_lrlrrrrllrrrlrlrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d9cc3c7338da780e760dccd1d8d9c7381cec0d59b3362d986cd6c1ad5a35ad0366b1c6e38d9c6e0d6c1b6474b5b1c3a1b33670d68d9c6e1ce3637072d39720ea35a71cce6366b0740
  decide +kernel

theorem part_lrlrrrrllrrrlrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrlrrrrllrrrlrlrll part_lrlrrrrllrrrlrlrlr

theorem part_lrlrrrrllrrrlrlrrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x72b9b1c5c8d65b38dc2d839b950
  decide +kernel

theorem part_lrlrrrrllrrrlrlrrllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2eb619c9ae66ce0e8ec61e38d3b9871c8792d3b8c5d23ac5c9e71b0bb1039b1b0dd26e46b4dd21b2396d9b1b360ecc36ce61c359b4d8d66d079b1c1ad9b1b360e83b2d9b0766c1b6c386d99b360f38dc0d9b36707603b36386766276c633cd8d84766c6d833b36136cd8d8791d9b1b8301d8ed50e706d95b398cd0e6ad6c6683aadc65a1b95b362d039b1c0db34dc68d66cd0ec5c9d730cf11ad39c7206d363706d36369b436706f476878e1e8ece7036d1e06f0d8dda1ce07666cd83a3ad863b38d9b07661b666ce0e83d1d87a387c8f3360eb987803ab561b5a878ec0d9ab6586cd6a1b56d33439ab6581b363700
  decide +kernel

theorem part_lrlrrrrllrrrlrlrrllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3398d99b346b3661b38d39d1e1cc3669b8d0369b46d368369b46e4da1ce39c0e66c6e370d63a71cda1cce0d9b1b635836b661b5b06e386b4e66cd835b33670366b9876078f439c3746d730738f007356cb4366ad960ead9686d5b2c06cd6cc366b4366ad6c6686cd5ccc0d9b1b36036b636359b346b981b36366c1b36369b0d9b06e6c6cd8733986e363786cc366c6cd80d9ad46cda1cd5ca366d40d9b46cd86cd6a366d06cd8d9b00
  decide +kernel

theorem part_lrlrrrrllrrrlrlrrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrlrrrrllrrrlrlrrllrl part_lrlrrrrllrrrlrlrrllrr

theorem part_lrlrrrrllrrrlrlrrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrlrrrrllrrrlrlrrlll part_lrlrrrrllrrrlrlrrllr

theorem part_lrlrrrrllrrrlrlrrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cab719728d997273c362d990e6d50
  decide +kernel

theorem part_lrlrrrrllrrrlrlrrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1f4c7707273b0d86e5c9b2763c3b1d83472d8dc63b1dc1d8ec1b20ee670d9d8c68dce361b3b18e6700dab9c6c4d5ce3887b1c738674f0dc3039e1b0763cc3c4e71e8e0e7336364db479c1b4ec1b8e0e671c9b70db0d9b4371c075ce386cec639e1b81adc636763874ec37006db8c9da50f3a363a39c71d01e3b0e700f6cc6d35a60f3ad03b335a6a1e7580eb4761ce1ae8e5d0dc0eb4e5a6b60d69ccd8e71ce01db3c61b59d8c075c9ad1cb4d6c83b99c3738e01d8eb4370eb54756cb21cf400
  decide +kernel

theorem part_lrlrrrrllrrrlrlrrlrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1f4f30787c9d6983cf40766cd0f383ad4760e6cd61b66b075a8dad407d387a6d03b83b5a6b60db36366c07b61d6c03ad358d69acd0769b581d6672cc3b3606cd999b398d8d0e6cb35b19836ccb9c6e1b11b6666ce70cc00
  decide +kernel

theorem part_lrlrrrrllrrrlrlrrlrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6f5a3ad079c1f2d1e5a0f381b9696b272cb9c6e10dad935cce7083aea1d6a6b66406db3986d361cd9e30d6c6cd80dd6c38eb61db00dad39c73836731b0d69d8ec39d81b3b18e673806db3986d386d9d8c35b1b3600dab6586d5cb0763ad5807b361d9b03cf03e670ecc1e76036ccba761b84d95ce8d886d69cce709b393b19ce8681bca750db7193b280d9ce6763835b1b39c0e9b336c706b63669b63601bad8766c1d6c36b36601b35b1d8ec39d06b36c63c7878f01b3636c761b8359b631b636c3b1d8036e6763835b1ccf1c0e733a706b6371c6d8ec007399b169e3c39c2d690d9b362d39c7385b20eab95a86d95a738e2d400
  decide +kernel

theorem part_lrlrrrrllrrrlrlrrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrlrrrrllrrrlrlrrlrrrl part_lrlrrrrllrrrlrlrrlrrrr

theorem part_lrlrrrrllrrrlrlrrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrlrlrrlrrl part_lrlrrrrllrrrlrlrrlrrr

theorem part_lrlrrrrllrrrlrlrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrlrrrrllrrrlrlrrlrl part_lrlrrrrllrrrlrlrrlrr

theorem part_lrlrrrrllrrrlrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrlrrrrllrrrlrlrrll part_lrlrrrrllrrrlrlrrlr

theorem part_lrlrrrrllrrrlrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e5c8e5d1ce1ae39c0eb9875a1d9cd0eb606cd8e6c0f38b9e139d1cec874ec1cce750e7407669b8d8733986f0e6375b078e0e69e36035d26e46b4dc80ecb661ce33718d9b079c71cd8d83ce1e1d8f06ba3c35d1ba00f2e47338766b43ad83ad61da0d91e716c9b36360f33b13c74799ce0c3c7278f1835d274bb2472ec60738e07666cc3999b23e3783636c6c1d8f0e639e86c0355b32e46ccb39b1b16b4c1cda0d99b31b38d986b35a1ada3635c6c396d91b1ae8d8366726ccd981b6711ccd3666cc35b0d9b1b386e36366c1ace5a0db21b3366365b235a6b43976471cbc8d86ba8ce5d9186cb66396c838d99b31b2d986b35a1ae8d8dd1b0d7466ba38365c9b2e41d40
  decide +kernel

theorem part_lrlrrrrllrrrlrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrlrlrrl part_lrlrrrrllrrrlrlrrr

theorem part_lrlrrrrllrrrlrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lrlrrrrllrrrlrlrl part_lrlrrrrllrrrlrlrr

theorem part_lrlrrrrllrrrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_lrlrrrrllrrrlrll part_lrlrrrrllrrrlrlr

theorem part_lrlrrrrllrrrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7665d9986ba686b4d83d9b86c6a3b3638d9c83ab647656cc0e9e5987380ee2d91e9eb05b883cc9dc6e113666c9ce2cea6d474e06ccdc6355b54d9aa3701d63a0
  decide +kernel

theorem part_lrlrrrrllrrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.r (by decide +kernel) part_lrlrrrrllrrrlrl part_lrlrrrrllrrrlrr

theorem part_lrlrrrrllrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l (by decide +kernel) part_lrlrrrrllrrrll part_lrlrrrrllrrrlr

theorem part_lrlrrrrllrrrrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cf29e50b578a72f491b8e2b6c7168e673615b8f0d9ce0cd0539e53ca1a6bc935e48ee70979c6cd84c76c4bce8d9b09828d6a6ad51e16ad68d5a6ad90dad0e1ad53aa39b42d5a6b36e11d4d3ac7906cda35b5069bd00
  decide +kernel

theorem part_lrlrrrrllrrrrllrlllll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d9b35a12eb4d68d69ad0e18ecda6d0975a6b474ba63a5d3070e0ecd8d9b06c72766c6cd8371b83b611da6d1b3618e4eb98e674c366d0e71ce076c40
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ecd8c7661d9b1b0f30766c70ee30ecd8db07660766c6c3cd8c3b36366c1d60ecd8d8766c61d9b1b360ee38072e9c39798e0e67663a1ccee31d00f3393a71cc3a71c9e4e398366d1b4dc80db66c38e4d6cd8d87478c36cd871c9ad9b1b360e3b183a71c9d38e9c1e638e4ecc71d8c07a9d46d36a03d9b18ed8c3b3636c1d983b4c769875b1b43b380ecd8d8766c61d9b1b360ecd8d81d9b1c3b3630ecd8d9b0766c6c0399e6386cecc741cced8c7439c76c63a01e9c74c7638e9c1d98e3a70ecc74798e06d3723726e601b5b36361b986dc31ad6c6c36c35b38706b66c6cd836ce0e6d870d6cd8d9b06b6c706cdc6d8381d38e9c3cc71b4e0ecc746e638771c3a36cc700f2b96395ccc356a6ae5a00
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ecc74798e1d98e8f31c1e6c63a3b8e1d0eb631e61db1c3a06e4dcc35cc6ba700eb4e5a399c9cce4366b40dd38e4e9c730db31c726d98e3c60e5a72d1cce4e67301e751b3603d8e8f31c39c76383b4c798769c3a1e63cc3b38740d731ae61ae9c35d3807969cb473398e6721ad366d01ba71cc74ce46d9c38db18dcc71b4e072d3968e6731d38e40ecd5a8d9b00
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lrlrrrrllrrrrllrllllrlll part_lrlrrrrllrrrrllrllllrllr

theorem part_lrlrrrrllrrrrllrllllrlrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d3a339e197373a0cd1ce8cb71e98646cd8d9ab46cd8370e4db1b1b36366c1b706e30d9b361ab5356a366ad606e1c9b36366c356a6ad46cd69b039b60dc603b356a6ad40
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6db36c1c69adc6d8370d91ad9b360e3935b36366c1b86c87670e8db18ece1d1b6383b3636c1d86db0c766c6d83cc36d8700
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b66c66ce371b0e66d8e072d66d361b3581b356a366c356c72d1ad368d9a6b40e6e701ad8cd9b1b360e5b398d9b0366ad1b361b3398e66ce06d8dc6cd806ce5a38dc71b386cd8db0d9b47380db19b34d8d9a6c369b1b34d680d5ca6ae51b34da6d06b4d68d669b346b4d36681b8dcea0366b471b36399b306d8cd99b387336701cad68e65b3435a6e4da0d9b1b63639c6c0dce1ccd9ab401d9cc6cd83b36366c0e5acd69b0d9b06b66c6d80ecd8d6c1d9b1ad81cb6731b360d6cd8db00ed38d6c6d8399b381d66d361b3606b63366c6b46b358d9ac1b4d8d69b40d6cd68d9b01d9cc6cd83b398d9b036c66d38d6c6d0e66ce06b66c6cd800
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrllrl part_lrlrrrrllrrrrllrllllrlrllrr

theorem part_lrlrrrrllrrrrllrllllrlrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrlll part_lrlrrrrllrrrrllrllllrlrllr

theorem part_lrlrrrrllrrrrllrllllrlrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b395b8c9ad37191b6c334db1b366c1c68db619a6e6371b360e3903b60
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6f19a6db0cd1b8cd36e70668758e393b8e1c78c3b19c9e71b0e3980
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrlrrrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d69b46b4d9a1b3683b36366c0e5ab58d5ac366c1b66c0ed38da6d0d9b0766c6cd81cb5a69ad35a1b360d6cd8db00ecd8d9b0d9a6cd60da6d1ad35a0766d46cd81ab56a6ad46d356a0db0766c6b61b358d9b06ce369b40ecd5ad0d9b03719b34d9a359a6b34356b46b4d681ae71ce00
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrlrrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8cd69ac6b4d61ad358d69cb06cd8d9ac359ac6cd6035ab5356a366b5036cd8753356a6ad41e0d9b19b358d9b0da6b1cd8366c6d1b358d9b01ad5a6ad61b35a681cea366b0d5a9ab51b34d68d669acd039c0da6c66b3535a6b0d65ad350d66b1ad3586b3535a6b01ada9b51b536a06cda70d6ad4da83c1ad35c8e35a6b1cd874d639c1acd68d9ad0d69ad1b35a0399ab668d5b3435a6b46ad9a03a9ad46b4d6874cd669acd1acb59a073b00
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrlrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrlrrrll part_lrlrrrrllrrrrllrllllrlrlrrrlr

theorem part_lrlrrrrllrrrrllrllllrlrlrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrlrrrl part_lrlrrrrllrrrrllrllllrlrlrrrr

theorem part_lrlrrrrllrrrrllrllllrlrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrlrrl part_lrlrrrrllrrrrllrllllrlrlrrr

theorem part_lrlrrrrllrrrrllrllllrlrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrlrl part_lrlrrrrllrrrrllrllllrlrlrr

theorem part_lrlrrrrllrrrrllrllllrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrll part_lrlrrrrllrrrrllrllllrlrlr

theorem part_lrlrrrrllrrrrllrllllrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad6cd8d6c1b6c6c1b638d9b1b360db81ada6c36d360d9c6cd8d6c1b6701b2d9cc6cd835b36366c0d9b1ad86b35b0d9ac1cdb80e5b3635b06b66c6b606cd8db0d9cc6cd8366cdb00769b0f30db6361d83cc7986da70ec0ecd8d6c1db1b06b66c6cd836ce0769b0ed360d6cd8db06d9c00dd8e34ec71c8db361c69b670e390e67273391e638e98ec71cc03a7466e32e6d8668dc669cdce0cd0db3871c9b98e391b39b1b60dc39366cd8da1b86e301e6ad4d5a80
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b5b35a6d0d9b06d9b1b606e39d1b360e1ad9cc6cd836cd8da0dc71b36366c1b81b4cd9a6cd1acd6366b06b4da3669ad035b358d9b03738753a8d59ab50783666d38d9b1b60d9b4e06b66c6cd81ce366c356a6ad46cd66b039c0766c6d83b3835b3636c1d83b3636c1d986d6c6c3b03b35b0d9b0766c6c1ad9b1b360db381d9b1b360eb6360d6cd8d9b06db1c00de333b19a3c666db0cd0e99c9d3391e638e4f31c7300dcae5395b8c8db8669b70e346db0cd366cdb071a076c0
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrrl part_lrlrrrrllrrrrllrllllrlrrr

theorem part_lrlrrrrllrrrrllrllllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_lrlrrrrllrrrrllrllllrlrl part_lrlrrrrllrrrrllrllllrlrr

theorem part_lrlrrrrllrrrrllrllllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrrllrllllrll part_lrlrrrrllrrrrllrllllrlr

theorem part_lrlrrrrllrrrrllrllllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrrrrllrrrrllrllllr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_lrlrrrrllrrrrllrllllrl part_lrlrrrrllrrrrllrllllrr

theorem part_lrlrrrrllrrrrllrllll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_lrlrrrrllrrrrllrlllll part_lrlrrrrllrrrrllrllllr

theorem part_lrlrrrrllrrrrllrlllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e71ce19b623d38e9d0eb1c758e8399cc738e740e746cd80f38e70cda61e9d1d3a1d63a3ac741cce639d1ce81b36366c03ce8e9d0cdc6e187a9c7998e874ceccc741ce8e74399ce81d3a36701e9c74e867339c30f998f23ccc7643b334791d99a3b20e7473a1ceb0e7580d69ae91b35b00399e6c4d1ccecd8c721d63b39c3343ac79c73866c80
  decide +kernel

theorem part_lrlrrrrllrrrrllrlllrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x75a3d3a3ac760d8e71ce183ad1e71d8e1b8738e70c0eb47ac75875a3ad07361ce39d0c1d68f63b0eb4760d9b0e7474e8700
  decide +kernel

theorem part_lrlrrrrllrrrrllrlllrlrrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7b4787a3d07389d63b0eb47583990f66c6c6cd8d8373398d9cc366ce1b3603b338d9b186d9b1b361b36366c03acd6399b386b606da66d31b38d9b06cd8da6d0d9c6cd8075a6cd8d836cd8d9b0e66cc6ce600eb4766c6c6cd8d81d8eb6335b181d68f33670d6c36731b40eb4766c6c6cd8d803b3636366c61b66c6cd86cd81d6c66b630db36366c366c0799b386d1b36360dacd9b0d9ac371ad80ecd8d8d9b1c1b6731b361b3636c01d63ad8ce60ec76c67303ac766c71b30758ecd8d8d9800
  decide +kernel

theorem part_lrlrrrrllrrrrllrlllrlrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7ad1da1ea3d07389d63ad0f2d1d6839c43d9b1b361b361b36366c366c0db6368db26d4366c6cd8371b1b8db06b6366c03cce635b0e66ce1ad81b69b1b4da1b38d9b06cd8da6c399b3600ecd8d9b0d9b1b361b3606d6c9b646e4da1b36369b41b368d9b4366c6cd807666cc6cd8d9b0d9b036d368da6d0d9b1b360da6d1b4da1b36366c00eb47671b361b361b3636075a3cce70db0d9b1b01e5a3b36366c366c35b1b361b603ad1d9b1b361b361b38d9b0d9b003b35b0d8d9b186d9b1b361b0766cc6d1b3630db36366c366c0766c6cd86cd86ce30db4da366c360ecd8d9b0d9b0d9b1c1b5a6b61b3686ce601d3cd8cd0eb1d9b19c83ac766c668758ecd8cd9800
  decide +kernel

theorem part_lrlrrrrllrrrrllrlllrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrlrrrrllrrrrllrlllrlrrll part_lrlrrrrllrrrrllrlllrlrrlr

theorem part_lrlrrrrllrrrrllrlllrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1eb4761d68eb41cce70758ec3ac75836c0f66c6c6cd8d83733670d9b0d9b1b3603ad8cd6c61b66c6cd86cd8d6c03ccd9c35b0e66ce1ad81b66c6d8da1b38d9b06b366c366c0766c6c6cd8d83733670d9cc366cc6cd803ad1d9b1b1b630763b6336981d68ece6368d9b183ad1d9b1b1b363803b633987671a1db19b0ece341d9b1b1b30ecd8db0d83b3638d98766c6d87301d3ac3a7660e9d99874eccd003ce3b1d836730e71d8e1b607b4cd986d6c6d1ad8da0799cc36ce36701d9b1c6b630db36366c366c6cd80ed336986d6c6d1ad8da01ceccd9839d683b1d6c66d8c1ceccd9807666c3b38d0ecd1d9c683ad8cd9875b1b47307666cc3b4d8e6039d61ceb074eccd0e7666800
  decide +kernel

theorem part_lrlrrrrllrrrrllrlllrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrrllrlllrlrrl part_lrlrrrrllrrrrllrlllrlrrr

theorem part_lrlrrrrllrrrrllrlllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lrlrrrrllrrrrllrlllrlrl part_lrlrrrrllrrrrllrlllrlrr

theorem part_lrlrrrrllrrrrllrlllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrrllrlllrll part_lrlrrrrllrrrrllrlllrlr

theorem part_lrlrrrrllrrrrllrlllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrrrrllrrrrllrlllr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_lrlrrrrllrrrrllrlllrl part_lrlrrrrllrrrrllrlllrr

theorem part_lrlrrrrllrrrrllrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lrlrrrrllrrrrllrllll part_lrlrrrrllrrrrllrlllr

theorem part_lrlrrrrllrrrrllrllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7c53ca35766c29aec50
  decide +kernel

theorem part_lrlrrrrllrrrrllrllrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7ac747998eb076663a3b3347641ce39d0e7473a06d368d9b03d4ea3a7504f6663ccc3b33479983b633476661d9b19c8ed8e340e7473a1ce8e7580e674c74ce9d06cd6c07a5d63874bacc61cba63a5d381b980f598e8ece331d90ec9c79c663a0e7473a1d3a3a740e9d1b4e81d9d4e827b3633661e71b18766c71b30ecd8dc360766c6c6b0ecd8c3b368d8d9c61d9b1b361b01d3ac3a7960e9d99874eccd01d2ea743a5d30d731cb9c03d2ec98e9764c3a5d4c74bb260d80
  decide +kernel

theorem part_lrlrrrrllrrrrllrllrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7d25e66d386386cf989876698cecd8d9c31d90ec99e71ce18e81d33a740ecda8d84f5d31ad1ae98d74c1b360eb988db938db1b43699ad8e83a9d1d8e874cec740da6d1b3681b5a746b4d68703d38d74c6d0db0791b56cc6b5874cec74399cc1b4e369b03ada70c0eb635d30d9b0d9b079c73861e673874ce9d06cd6c1b36366c0eb4da366c36075d31ad86b635a1b360ecd8c3d33b1d0e99d3a0d9cc74ce740d9b1b360769b46d3686c03a5e4c6ba61d2ec9d0e974c075b1b361cbb24d7921a0
  decide +kernel
