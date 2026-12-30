module

public import PeakReview.Proofs.MixM4.Part0100

/-! Mixed root 4, leaves 1983401 through 2002632 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrrrrlrrrll : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72e4d2f2b46ab6719b2c1ec7072d93a1ea8bc50e766471b8c6d1cb9361cacd6366c6cc6cd8c366c66cac6cd366366c6ce0356c6d86acd960d9b19b363a1cb90f2cd61acb66c672c1d38e9d07635b0dc340
  decide +kernel

theorem part_lrrrlllrrrrlrrrlrl : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b62d6e1cd8d86ad90d9c6ce1b61d8e71ce0ec738dc03cb3586b2e71b1b1cb40d6b46d1ad35a35b074cdb1c0ec9b6c9b06cea7641d4dad0dc371839b3636c1d8db1b41db0eb6075a6cd839b36366c0f1e81b36366c3671b383b1b361b6366c0d5b46cd8db06d3636c6c1cd9b1b60e9b63601b32ce54d9b1b866d8d8c366c6c66ce2c6cd9b0d9b0d9b0d9b46cd8683569aad472ad536c6c672b01d8dc6c3723b361cd9b03a6cd8e6c1ce71b0756d83b4da0365ad8d9b0d9c6ce06e38d9c368db1b6361ad8d9b00d56a6cd8cd51b32ce54d9b1b619b636306b638d69ad1b600
  decide +kernel

theorem part_lrrrlllrrrrlrrrlrr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x764db38d9c360d9d643a5b6386b90d9d86ce30d6c6cd86cb64766c39b381d8d9b0db1b360ecd8766c072cd8e71cc738d0d9c6cc72c6d8d9b0d9b1b3806b4e65a355a9b36336710d6c5ad35a06cbc731b90dc9b1cd9b0f1b380ec9b671cc6c0d6c71ad356a1cb6c40
  decide +kernel

theorem part_lrrrlllrrrrlrrrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllrrrrlrrrlrl part_lrrrlllrrrrlrrrlrr

theorem part_lrrrlllrrrrlrrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrrrrlrrrll part_lrrrlllrrrrlrrrlr

theorem part_lrrrlllrrrrlrrrr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d9bc83ae0eb9c69e2c1ec0ebc9cb07b07ac3d80f25f4e1cbb61d907ae4d80fc8878e791d83723a764e3d1ec0eb47646f40d973663721ad366b36407d3872f61c1d93b200
  decide +kernel

theorem part_lrrrlllrrrrlrrr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllrrrrlrrrl part_lrrrlllrrrrlrrrr

theorem part_lrrrlllrrrrlrr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlllrrrrlrrl part_lrrrlllrrrrlrrr

theorem part_lrrrlllrrrrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlllrrrrlrl part_lrrrlllrrrrlrr

theorem part_lrrrlllrrrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllrrrrll part_lrrrlllrrrrlr

theorem part_lrrrlllrrrrrlllll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x76635b360dd0dd18db4da366d07539b1ce06b34d9b1b360d9b1ac78d9b01b34d9b1b360d9a6c73836cd8d86b366c6cd803666cd8d86cd8e7076636cd81d98d6cd83741d36c6d86da0ecd1b36360eb635a36c6d81cda6d86cda03b3639c1d39c6e06cd366c6cd835a6c7380376668db33660cdd4478ad66cd8d9b06ccd8d9b1b36073ad076668d6cd8d98380
  decide +kernel

theorem part_lrrrlllrrrrrllllr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e6c73839ce360d6ccd986cd366c6cd03666cd8d686cd8e6cd81d98dacd80ea6d99a19ad8d68da6c39b361b86e3681d35b1b361b635b03acd1b636c36d03b36366c35b1b3606d6c6b61b36c00e6cda39b0758e71b81d9b1cd83cd8dc079c6e0e9b360d66cd8d61b34e6cd806da359b0e369c66d2c6e368da6c0ea6d99a19b3635a3699c39c6cd8738d6c00dc59b34d9b1b34359ac6c3a6d9835b34d986cd366c6cd81ba06d9a36cd8339d618ed8d876706b66c366d81b3358e6cd83666cc73836cd1b66c00
  decide +kernel

theorem part_lrrrlllrrrrrllll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllrrrrrlllll part_lrrrlllrrrrrllllr

theorem part_lrrrlllrrrrrlllr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ba76619a359ad66c3666d83a7660ec6d9870370e76630
  decide +kernel

theorem part_lrrrlllrrrrrlll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllrrrrrllll part_lrrrlllrrrrrlllr

theorem part_lrrrlllrrrrrllr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b52eb31ad9b1b071ba31b66c6cd86d366c0ea6d8d6c366d80d66cd8d9b06ccd6366c6cd80d9c6c6cd8d9b06cd8d9c371b3607666c8d5b3636601b3366c6cd8366c6cd8d9b03a9b59a0ecc6b5a6c1b83a6cd8d9b0d9b1b360759a35b1ad86d36c0759b31b35b03b35a39b01cdb1ad86d8db03ac6d36c366d036669b36366c1b36366366c6cd801e75168db666c356ccd9838ea7666a181b6cd8e1b3366c6cd81cecb073b230dd199acd8d9b1b360d9b1b1b8d9b036cd8d986ad9b1b36035b36361acd9b1ad074eb300df140
  decide +kernel

theorem part_lrrrlllrrrrrll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrrrlll part_lrrrlllrrrrrllr

theorem part_lrrrlllrrrrrlrllll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x73a333b1d1e8f6078f0e740d59ac7636355873358ec74d81ad3566b0d66a6acd580d99bae1c3a5e8f806ad3959ab0d66a72cd58369b61ab59a80eea331d9b0e9b360ecd8766c0eb61d986d98d6cd80d9b1b31b32c798d9b0d6c6cd81d8d9b0d6c6cc39b8d876366c01af476c1cea1cec30ec731acb1d9b0e9b3607670e9cc3b361d9b01cacd58d9b1b361b38b0d99672b1b6366c35b1b3800
  decide +kernel

theorem part_lrrrlllrrrrrlrlllr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d38f47c0f471cec0dd9c3874bad876700d5a72b3586b35365672b06d5a356b3503c9cbc46f21cd8dc1d4d6b0dd40f46675b0ecd83acc6b983d1ec1ba06cd8d98d9963b1b361ad8d9b03b1b361ad8e61dc6c3a6cd80e566b1b36366c366586ccb3958e66c6cd86cd8d9b007a2d358f25d6c3b381d6c3c8f47b00e566b1b363670d9b1b06ccb3958ec6cd86b636606b2e566b0d66a6ccb8e5600
  decide +kernel

theorem part_lrrrlllrrrrrlrlll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrlllrrrrrlrllll part_lrrrlllrrrrrlrlllr

theorem part_lrrrlllrrrrrlrllr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x763a73475c3b0763a36c6b701ab358ec6c6b634399ab1e63a6c03b1acd63b1d343a6b1e63b0355cacd61ab353b1a6ac03b1ad9c1b87a31d9b0e9b360eb61d9b03ad87670798d6ce01d6c3cc3b1ad9c0dcc6b706e839d19b36366c36c6c6cd81d9b0e9b360ecd8766c00ec6b61ba1e8c766c39b360ecd8766c0ec747635b01d98ec3c760db1b361ba0db34d9b1b360766c3b360ecd8766c01af31ad9c1ba1e8c3746675b0f30dcc6b6703731adc1ba00
  decide +kernel

theorem part_lrrrlllrrrrrlrll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllrrrrrlrlll part_lrrrlllrrrrrlrllr

theorem part_lrrrlllrrrrrlrlr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d8
  decide +kernel

theorem part_lrrrlllrrrrrlrl : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllrrrrrlrll part_lrrrlllrrrrrlrlr

theorem part_lrrrlllrrrrrlrrlll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7d193b1d1d63b0738e9ae606acd63a6b1ad8d8366c74e680d78f0dd0dd1873358ecc74d83a71d8ec0d66b1b3634e561acd63b1b1ad3403cc6b6706e86e8c79c6c3a738d83b339879c7380ea761ae4d6ce01ccdb0d9c730db31ad9b03cc6b6706e83a6cda361d98db1b076c6c6d36c0e9b368d9b01e71b0e9b360f339c1e71b800
  decide +kernel

theorem part_lrrrlllrrrrrlrrllr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e8cceb61d9b07a3d81e8f43740d69a6ac76366c35b1b30734e68ecd874d9b01acd6365672b0d66b1b36366365603d1ec1ba1ba31d366c3c8eb61d9b03ad1d687a3d806b358d9b1b1b2b0d59ab1d8d98d6c6c0d69ab3586b34e566ac03ba8cc766c3a6cd83666cd8d9b06cd8e6cd80e67361b38e706d98d6b4d80d9b1b361b36366c1b66c39b1ce0d5b361ce3701b6366c35b1b360e9b368e70758e71ce006b7346ae706e86ea30ec6cd86b6367079c7383a6cd81d9b0e9b360d99b363586cd8e701b32d8e56399ce1b361ce36366c0d9b1b361b32e1b98e71b0d7386cd800
  decide +kernel

theorem part_lrrrlllrrrrrlrrll : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrrrrrlrrlll part_lrrrlllrrrrrlrrllr

theorem part_lrrrlllrrrrrlrrlr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x74dcc3c363b361d9b075b0ecd81d8e8ec6d980ec761d8d6cc1d8d6c3706dc6c3cc6cd83ce361d9b03b361d9b075b0ecd8035d8db38370f186ccd9b61b38d87636cc1e636ce0dc0374db0f0d1ccce9d1d8d6cc1d36c3701cf8cc0
  decide +kernel

theorem part_lrrrlllrrrrrlrrl : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlllrrrrrlrrll part_lrrrlllrrrrrlrrlr

theorem part_lrrrlllrrrrrlrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x764
  decide +kernel

theorem part_lrrrlllrrrrrlrr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlllrrrrrlrrl part_lrrrlllrrrrrlrrr

theorem part_lrrrlllrrrrrlr : start.l.r.r.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllrrrrrlrl part_lrrrlllrrrrrlrr

theorem part_lrrrlllrrrrrl : start.l.r.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlllrrrrrll part_lrrrlllrrrrrlr

theorem part_lrrrlllrrrrrrllll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74db0cf139c6c738e7603669cd1b34d63a706b35a35a6cd0371ba1b31cb639c6c1acd63669b3435b1acd680e7339b60d9b61b361ce0d9b1cce6076668d9b1ccdb1b606cd8d9b00de3c38e766861d8e6371cc3b387983a6e361d8d9b06cd36cd0d99ac6c0e666a6cd3586cd8e63671a3b1b386e398073b0cd3a71b1e3b0dd0399a6a74d86d8d9c3671cc3b3873981ad3668d59a9b34d601b6635b360e3a6d9863b387987638766c3b3836cc6b66c03a71cec1ad9b0d9b0dc1d9b0e9b383cc743b6361cd9c1e63a00
  decide +kernel

theorem part_lrrrlllrrrrrrlllr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cdb0d9c6c37436cc6b66c1c3b6361cd9c1e63a1db1b0ece0ec7603b387987387670f30e9b6073b0cd9b1b361b36366c0f45b36366c3671b1b3600dcec3346adb1b361c7636c3039d8669d9b0ece0ec6d9b035acd86ccd9b1ac1ce81ad9c366d8370e9e618f38dc1d366c1d70f30766c3b360db346cd66c01d3ba3340
  decide +kernel

theorem part_lrrrlllrrrrrrlll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllrrrrrrllll part_lrrrlllrrrrrrlllr

theorem part_lrrrlllrrrrrrllr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x764
  decide +kernel

theorem part_lrrrlllrrrrrrll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrrrrlll part_lrrrlllrrrrrrllr

theorem part_lrrrlllrrrrrrlrlll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ccd8e6cd83669b31ce0ecd1b59b0359b3636686ccd366c6cd81ceb03a6cd8d9b0d69b3607668d6c6cd86cd681d9b31b360ecd8db01cd9b1b361ad366c0eb1ad8d9b0d9ad80ecd6366c1d9b1b600ecd68db074db1b06b3666cc366c6c1d9b1cd8373637036b361acd99b301d636d83366c6cd86cd8d9b03a9b36366c366c6cd81b6668d9b1b361b66c075b1b361b35b03b35b0e6c00d6d99b0d9b33660dc3ac6d66c1873b0cd3b387987636c1acd99b30d9b1b66839d00
  decide +kernel

theorem part_lrrrlllrrrrrrlrllr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x79d8668e731cd1e63a1dc6c39b3835acd87336cc06b358da6c35c731ccd1ce639cc035ce370eb1b61873358e9c39cc7347670f303669b346ccd639a6b00e7619e2763a3b1b60d9b661b36361cec06e6366c370ec6e618ecc747387670f30db1b3600
  decide +kernel

theorem part_lrrrlllrrrrrrlrll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllrrrrrrlrlll part_lrrrlllrrrrrrlrllr

theorem part_lrrrlllrrrrrrlrlr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ab5acd86ccdb306e87668dacd830e9b6619b8c7670f30db1ad9b03666ccd986cd8d873b00dd0f3ac3346b6b361acd99b306e1d3b30c18
  decide +kernel

theorem part_lrrrlllrrrrrrlrl : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllrrrrrrlrll part_lrrrlllrrrrrrlrlr

theorem part_lrrrlllrrrrrrlrr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlllrrrrrrlr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllrrrrrrlrl part_lrrrlllrrrrrrlrr

theorem part_lrrrlllrrrrrrl : start.l.r.r.r.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllrrrrrrll part_lrrrlllrrrrrrlr

theorem part_lrrrlllrrrrrrrlll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e38d9ce1d836c3978e1f0b47c939766c3c81aad9c6728d9c66a6cd8d9c366c60ea6ab6716a06cd8ea9e591ad80f272c6f21d4e8d56ccb35836753a06ce366c76078b4d8f271db0ecd81d9b83c8f1ec0371b19b2c6cd8db0d9b0e6c6e1b381ce370d9b0d9b18d6cd8738dc1b339b0d9b01cab5366c672a36659cac6cd8db0ce71b860367937c381aadc6c672c3959ac738dc366c367183a9d1b67166a00
  decide +kernel

theorem part_lrrrlllrrrrrrrllr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8ecb64d86cb5b1b361cb90754f2c83c6e3b03b1b98d9b0d9b1b383b8d87366c0e9b361d8d9b0771b0ecd80dc71b31b1ad8d9c366c73073370d9b0d9c6cc3ad1b8d86adb0d9b007365d8d9c3721e3670d8db361d8d9b01d969b0d96cd8d9c397200ec6ce398d8e9b361ad8d9c0ec6ce1e398766c3a6cd80d56cd8d98e586ce33535b1b361b3636601ee49b2ec6ce1e41b3cb2074ecd87366c1d6c3b3606cdb0d9c6c3a6d981ad8d9b0d9b1cc3a6e361d8d9b03b1b361ad8d9b0771b0e6cd803a763663c68ecd8766c0ecd874d9875b0ece03671a6b1ad8d9b0d9b1cc1b36398d968e9b361b6367000
  decide +kernel

theorem part_lrrrlllrrrrrrrll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrrrrrlll part_lrrrlllrrrrrrrllr

theorem part_lrrrlllrrrrrrrlr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8
  decide +kernel

theorem part_lrrrlllrrrrrrrl : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllrrrrrrrll part_lrrrlllrrrrrrrlr

theorem part_lrrrlllrrrrrrrrllll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6eccc6d866e8c35b4d86cd8e706ccd9b0e71b06d6c6cd86d35b03ac6d36c366d01d366d1cd83b31ce39c0ed8d8da6d81cd9b473601b368d9b0d9b0d9b1cd863669b361b36c36c1b36366c39b1b036c6c6d3686e361b36366c366c1ad99b30d6c6b61b4db036669b4d9b06d36c36d003d16759cd83cd3703783d1ec1b81b36366c366c39c7386cd836cd1b368e6c1ab66c39c6e035b361b8d86cce70d9b0736c6d86d3683b31b3639c039c6e19b32c6cd8db0d9c36c6c61cd8e70e39c6c6359ac6cda1cd8d86cda366c366c00
  decide +kernel

theorem part_lrrrlllrrrrrrrrlllr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7a3d83750e7618ecd8791d66cd83cce701d9b0ecd83d875b00d9b19b2b1ce39c366c39c6c6ce06cd8e4d9b18d7386cd873370d9b01ab3539c6c66ccb0e566ac738d8e366c603a9c7b0f607b0e361cbb8e1c3c9c767383b38072b35366c66cd8c365672b1b363670d9b18356b46d86ad4d99672b00
  decide +kernel

theorem part_lrrrlllrrrrrrrrlll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllrrrrrrrrllll part_lrrrlllrrrrrrrrlllr

theorem part_lrrrlllrrrrrrrrllr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x771c38eada1d9b80ecd87647a3d80d973670f21e4e3b36370771c03956a738d8cd9b186cd8ce5639c7386ce1b8d8c1aad56a356a6ccb39503e49cbb361c1cf21e55355b3633950e6753a039d8669d9b0ecd83783b61d9b073a81b3636c3670db1b1b30d6d86d8d86d36366c0d9b1b361ce361b36366c371b0758d9ad86cd836cd86cd8db00d9b19b389b3639366c6873636336c6c6366c6d86e386d8d8d9807b0eb83743ac7618ece1c76c3b381da6c3b23d1db00d9b19b38c6cd8d9c366c721b36370d9c371b18d66d86d8d86d8d8d9b01ab4d9c67323956a9b363366c600
  decide +kernel

theorem part_lrrrlllrrrrrrrrll : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrrrrrrlll part_lrrrlllrrrrrrrrllr

theorem part_lrrrlllrrrrrrrrlrl : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7d163b361d9875b0ecd81d8ec3a6d981ad8d8d9b1a3b1b361b6366c0e9b1d8d8766c3a6cd8035e8f0dc35874d8d6c68ecd8736703cc74d875b0ecc0e566b1b36366366c6c1ad8d3958ec6ce1ad8e600e9d9866c79c6c3a6cd835b36361b3366c6cd80d9b34d86cce61d636cd01ad9b0d99b0e9d983a6d9870db3639c1d639c6c1d9b1cd83ce39c0771b0e6cd8366cd361b339b3400
  decide +kernel

theorem part_lrrrlllrrrrrrrrlrr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6bd1e1b86b0d6c6cd86cd8d9c1b9c6c3ac6cd81d366c3b1b360ecd8766c06cd8e4d9c63669ce1b361ce39c366c0d9b1b31b36391ad9b0d9b0d9ce1b3600db31b38d93635cc6cd86cd8d9b035b1b386ce3661d366c3b1b3603596cd8d93961b38cd4e66c6cd86cd8d98039d9b0ecd836cd1ad99b035b361b336c1ceb036c6cd86cd8d9c1db1b0e6cd81d4e71b0ec6cd83b3636c1dc6c01e7619a3a6cd876366c1d9b0ece0766c3b360d6cd8733669b01b36398d9c723b1b386e39835b1b361b3636707371b0ec6cd800
  decide +kernel

theorem part_lrrrlllrrrrrrrrlr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllrrrrrrrrlrl part_lrrrlllrrrrrrrrlrr

theorem part_lrrrlllrrrrrrrrl : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllrrrrrrrrll part_lrrrlllrrrrrrrrlr

theorem part_lrrrlllrrrrrrrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8
  decide +kernel

theorem part_lrrrlllrrrrrrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllrrrrrrrrl part_lrrrlllrrrrrrrrr

theorem part_lrrrlllrrrrrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllrrrrrrrl part_lrrrlllrrrrrrrr

theorem part_lrrrlllrrrrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllrrrrrrl part_lrrrlllrrrrrrr

theorem part_lrrrlllrrrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlllrrrrrl part_lrrrlllrrrrrr

theorem part_lrrrlllrrrr : start.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllrrrrl part_lrrrlllrrrrr

theorem part_lrrrlllrrr : start.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrrrl part_lrrrlllrrrr

theorem part_lrrrlllrr : start.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrrl part_lrrrlllrrr

theorem part_lrrrlllr : start.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllrl part_lrrrlllrr

theorem part_lrrrlll : start.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllll part_lrrrlllr

theorem part_lrrrllrlllll : start.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b2d35a65b2365a6b4cb64366c6cd8d61b363568366ad1b365a1ad98d6c0e9749ad16b4d26cd8d9b0da6d60adb1ad86c51d36c362b5a69366c6cd874db056d8d6c36286b36366c3a574a72d46ad4d83596c9ce34ad69906b2d935a6c5b323665b26e362b6990d9a6c6cd8d9b06b365a80b669ad33585acd8d996b226cd5a366ad06b662d9b344d6c6b6074e8d8d98d9b1a74db06d8cd82b66c6cc6ad4da6d8366c14d65b26cd2b6651b2b64d995b3283666c73362d9916ccb64d9b16cc89acd96a359b2b50135b386b5874c5cb4c6cd358d9b16cd2365ac6cd2d990d66b33586b356c0b666b2d86ccd96c8758ea11ad636c34b664d5b1b32d646b3596c86b59a35ac16ccd968d9ab43a7420
  decide +kernel

theorem part_lrrrllrllllrl : start.l.r.r.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366359b1b360d9a6b1b36366c0d99b33586b3666b0366c6cd8d986ccd9a6b06b663ac0ecc5d989ad1cb4d686ccd8d9b1b360d66c6c35acd86b59a0b666cd3586cd87663b0474ba4d68d69b0d99b1b361d63b05ad8d6c3a621acd8d9a39726c72e4d83669b31ad3635a6c06b4d8d9b0ec5d89d2e91d2e935a0d9b1b361d8e8d8b5a6c0d99ac6b4d8d9a1b3358d9b1b300b666b1b3636686b355a1b359a35b306ccd99ac366b0ec741acd8d6c6b61b1d3a342d66c6cd8e9d1a13669b31aad9b06ccd6356a0d9b1b3474e8d2d991aad3665ac86b34d9a6cc3669b335804
  decide +kernel

theorem part_lrrrllrllllrrll : start.l.r.r.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrllllrrlrl : start.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x73359b0d99ad3583b1b5836cc6b6686c3b1cc6b98c6b36366c6cd83666b1ad9b01b34d98d5b360d6cc6ad4366ccd86ccd9a6b00d69ad0d9b1ab1b361b6635b306b59b0d9b0e741b6398db18e99d8c3b1c6d8a6ccd6cc366b01a39c69ac6ccd9b1b30d99b660ecc7660db31ad6686c1b361d3a34d98db1b1b361b6636c1adb0d6c39c0e436cc6b686c6e346cd5a35ab44d9b61b3360d99b1b361d8ec056b635b0dc39d1a3a57629acd8d9b06b93b1b6029ad34b664d6c6b61b15d2ec4d688d6996cc9b635b0d8ae9d1b140
  decide +kernel

theorem part_lrrrllrllllrrlrr : start.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x74ba4d8b5a64d9b1b361d3a15b635b0d8a3a746c5b326cd8d3a742db1a6c44d9b1b361ab53635a6c1b36366c35a65b320d996c9d2e9362d6991b4cd63a66c5ad3426ccd6366c6cd83666b1b2d40
  decide +kernel

theorem part_lrrrllrllllrrlr : start.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrllrllllrrlrl part_lrrrllrllllrrlrr

theorem part_lrrrllrllllrrl : start.l.r.r.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllrllllrrll part_lrrrllrllllrrlr

theorem part_lrrrllrllllrrrl : start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrllllrrrrll : start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b666c2d66c4e97622ecc5b626b44d9b1b31b2d1b66365686ccd9b1b30d99b36366056b3362db1b135acd85ad66c2235b1b361d3a1762db135a1b663568d6ad13666cd3586ccd82d99b1b361b6636d044e5729ab51ab5361b3669ac2b5b34d853b315d98a3b315d98a74ae506ad4d6356a6c35b33616b6274ba45d8bb135a20
  decide +kernel
