module

public import PeakReview.Proofs.MixM6.Part0001

/-! Mixed root 6, leaves 35577 through 53249 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrllrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38d8e70db46c735ac1b636a39b40d95cda28dca6b535ca84e69b61cd87335a36786cd3c41ccd8d96c8e6c6b6681b4da39c367873939a1ce39a730366c6cb646ce39a73407393726d342b9b2734e7186d4da6b4c146ad4d5b2a6b5423669b34d64d66c6b34c2d5a72b544d946b4d9b1ad1b52d36a93586ccd5a8da356a5b26cb92d9726a26b419b4ada953595ad32d52a26b5a282
  decide +kernel

theorem part_lllllrrrlrllrrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3b361d9b06c6da8dab5a509ad358d3590dd9b0ecd0d8dab651b56a13550
  decide +kernel

theorem part_lllllrrrlrllrrrrlll : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x75a35699acc6b3350
  decide +kernel

theorem part_lllllrrrlrllrrrrllrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f18e6770f80d9c71b3c70e7306cd8e674e35a035ad1b34f1e1b8cb941b358e8da7503746cd98e71c6e39b439e01b36b43696cd8c0f519e31d9b0ed366c0eb4756c81b3a639c39cc730e66cd8d68da87335a6c6d01f0e395a3d87872b0f31da1b36398b66c47538d69a960d69ac6b361cb93656cc81af1788e66c6ecd0db1b5a43c7383751d3a87380d66cc6cd8ce59ac72ac039e986eb41cba46ce4e723c66d3473c3b84367278cf241acd9ac74e8395d29ab46ad3561ad58d81d698eac3ad13968ec6764d475b0ec3b4d8474cea6a3a9d1d6887633a4e66836b34d1cad4d4d5a356980
  decide +kernel

theorem part_lllllrrrlrllrrrrllrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x766b1b33960ecd8d9b03b36359b07669b340d9e4e3a639c1d9b1b3607a674c730ecd36680
  decide +kernel

theorem part_lllllrrrlrllrrrrllr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.r (by decide +kernel) part_lllllrrrlrllrrrrllrl part_lllllrrrlrllrrrrllrr

theorem part_lllllrrrlrllrrrrll : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrllrrrrlll part_lllllrrrlrllrrrrllr

theorem part_lllllrrrlrllrrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce3c9e703a74369d344d7274ba46ccec69e30e69e98d03b27661d4ec1cc764d3a9a26b53ad361a76b431d5a33d11d698ceac6036674e89ae9d10dd86c6b4d689b4e6b3236a6e54369c46ec3d0d8d69ad137386ad8c9db0d6991b654daa86b4d5a213a9d3552e94d968d58d590
  decide +kernel

theorem part_lllllrrrlrllrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lllllrrrlrllrrrrll part_lllllrrrlrllrrrrlr

theorem part_lllllrrrlrllrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d93b6360e9c6c9ba366c6d80db26ccdd10f26ce346cdc4da6d1ca135a734b94d9b25e39236974a35a43bb078735b1b360f4d6c06d6c6c3d3b0366ce9c39c1d9b1b3601e9c39b1ad0ee87360e6ce63706cda3a5b21db1b360e6c6ba40ed8e1b63598733a366d387368366d8d86d4e35ab43601cd9d3a0d5a9cad472b53a56a1ad4d6a80
  decide +kernel

theorem part_lllllrrrlrllrrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrllrrrrl part_lllllrrrlrllrrrrr

theorem part_lllllrrrlrllrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lllllrrrlrllrrrl part_lllllrrrlrllrrrr

theorem part_lllllrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrlrllrrl part_lllllrrrlrllrrr

theorem part_lllllrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrllrl part_lllllrrrlrllrr

theorem part_lllllrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrlll part_lllllrrrlrllr

theorem part_lllllrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8b53535a5cb26ad90c
  decide +kernel

theorem part_lllllrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd39c35a4e669d38637a3346cd8e69b1ad06ae71b0ec0da9a756c8c3a6c9cd69b073c1ad3593873698e689b695d28ec3aa98d691b53439e1b1b4e1b326ad34736a63644ea6ccd66c1d98e87ac3a47a8b1ecd0f0d3a9b363661d9a6cd81e8c3d876631e3478cd1b4d93a66cc68ea6cd8e61b35b18dac0ea69d5a303a66c75531ab535a835756c8c9b3363ad9b06b4ea1ea3a472c1ab4d5a0ead91b1e886aec78730d59b363643a9b583a9b54783c6d4e1ce47330db1a74d874d39b06cd8d35a68738da6c2763c3c6366c6da1d8db06d368db03c6731b3346d8db0e6b31b901ce2e4d535ca6ab9681b369b1b1733663689a39c6aba6731b46a4da839c67900
  decide +kernel

theorem part_lllllrrrlrlrrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3639371ce0d9b1a6d8db03671c9b8dd0db10dd1b4d9366cc139b1d874d8db073639c39b8366e86d8e6d073639b806ec783b1c9e278e4f1839b61b63598e6c6cd380366c69b63706cd8d3b1b06cda6c369366ce1b21ce39c9b427363b0e6c78366b4e86d366b41b636d81b3a6366cd836c6da03c71e31e3939369a1cd8db0e6c6cd31b8d6600d9a9b3353713669b49cd8e42d99a73335913651b8d6c8d69b2d1732d4db1b1c9cc89b4b6a41b35399b31ce3986b64dc85b3634d72635b19b4c26a8db1ad91cd34d62db1b46d31ce391d8e369c39c721355ab5880
  decide +kernel

theorem part_lllllrrrlrlrrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8f0f18dd1b1cd8758d8db03a73339986e70e69cd1cd3980d69e38f18758e9cb4d680f19cc7363b0e6c781ad3668e71cc6d34d9a06f19cc366b4d6680d9ad91ad358b665a9d8e393991355ad21cda356b589b41d368d56b34d626d439c6d5380
  decide +kernel

theorem part_lllllrrrlrlrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlrlrrrlll part_lllllrrrlrlrrrllr

theorem part_lllllrrrlrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cd9a6cd83b66c0dab66c1eb40de31ccf387c06ccda6c369e341ba366c6cf19a078cd8ecd879b36075a3b503666cc78e4e68378b46cd8f1a6c734d8036b4d86b4d9b0d9b21eb436cd86d41d6c35b361b43d61d6381ad370e64d69b361b39a86cc8dae61b36399cd06d35733958366c66ce0356c6c9b3635a39a9cd0d51d9a366c6cd836738d6399b06cad9b003b8c9d1eb464ea1ad9b51ce16d8e236cd8d9a2d69b106b635a359ac6ad355a80f19cc6d6c6cd83b5a0ecd366c1db34078e70d8da70e6cd399cc1ad8da396b63076cd0db1b41cd69b360d9a6b4d686b669a0f5a1b63a806cd8f2a63666b4d80
  decide +kernel

theorem part_lllllrrrlrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1dc38ed8d9b07740ed8d87741ba366c6c36b6366c03d386e8d87639c1cd9b1b0d6c6cd86d390ed6c1ba3681e4e71a3d386e360d9b26cd8e51cd9b1b8366c72e40399d4c6e5635b632e506d38d6c6d50378c78cedb0781b33c7386c3b1ce1cc7a6b60e6c6b90ee1ce01b3639d0d99b4c0
  decide +kernel

theorem part_lllllrrrlrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrlrrrlrll part_lllllrrrlrlrrrlrlr

theorem part_lllllrrrlrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b5e30e66c78dc363c7386c0d9b1b361b35a0f1b36367306cd68db03ccd1b3636c6c6cc1b34e6730d6b41cd69b360dad1d80
  decide +kernel

theorem part_lllllrrrlrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrrlrl part_lllllrrrlrlrrrlrr

theorem part_lllllrrrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrll part_lllllrrrlrlrrrlr

theorem part_lllllrrrlrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd39b0da760e71a6d8d0e6cce61369d873c1b34e686cd688d9a9ccd36635a68b6669b3391354734d69a5ad362682
  decide +kernel

theorem part_lllllrrrlrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4eec0e7a8372736439cc73613a9c794f28753cca1ad88f19cc7a760ec39b34d9b076b601ce70d8db1b0e9d38d1dc371b074d66c68f61d68ec01b398e6794e0d69acd680e78731cd93686d3626d4e8e9c36b6326e9436646b4dad9b07ad07b343c0d99ac736c63c753839c9ce40e71cc7b464f28dd29c1b3366a6cd00dc9e9c1b364e6cd8d81b939c6c87939c68e6c9b3636426d568d738cb6643aa6e7190e711ad370d93ae61b36366c0db1b275a366c6c0e761b1b3689ba3c36366c439b26cd70d91b5366c6135b3634b9b1b11b366b196b58e886da6d1a4eccd8d921b356a20
  decide +kernel

theorem part_lllllrrrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrl part_lllllrrrlrlrrrrr

theorem part_lllllrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrrl part_lllllrrrlrlrrrr

theorem part_lllllrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrl part_lllllrrrlrlrrr

theorem part_lllllrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrlrl part_lllllrrrlrlrr

theorem part_lllllrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrll part_lllllrrrlrlr

theorem part_lllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7566738a3acd9b16cd20f547ab503d470ecce93674e0d99d26ce7039c36cd927719ba2449d69d874e86c7574e24ee648912f596b21eb41e8c6ecb475a0e61cdb1d8763b073361b9ad8d84fa6d823b36731ce09ecd8d9b043b64ecd8275b2766c105d8e3b13668f709e47d36684f621f4d85d88f669b0bb1023d8ccd98f99cc6c27b36366c11ecd8d84f5a6b421ec9d9b04f64ecd082d9ead44e3e263d66c2d1e50436cd8d8f49ec912d9a6c7b31748f662e90e9d046d57a4e896cf4b1d1d30813a6669aaf649d12ea496ccd98fb34d13a3a63a985ead447568b1d4bd48d608
  decide +kernel

theorem part_lllllrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad3b165d2c8db0ec760d9d531b361d30ec9b1b8726cb4d4d5a6d439c1cb935a3a6a6685e32ec761a359b1cd5b360bd44d609b65a2eb511ad53ad0e70d35a6c9693b199d331b5366c36b60b99355b361720b6a75a10bb199d8ec31cd9a6b360bad44d635a756c8bd1363b34d66c1756a272c17666cc275a8b04
  decide +kernel

theorem part_lllllrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9a35ad236a6c369b1d8367c6693d8cd21b3a7506ce7436c0da733c61b358d678b41a6cd9b1b360c6b4ec71d88d9b1ed0b93c5a0cd9b34d9b04763c39b1d8371b8761b39c3b03b85a7a6b60bc46da6cd833ba13746cd8d9b066da6cd820d35c9e33b11b358e59dc2d068ec761d89d8ec3b11cd9b1b360bcd684e6cd8d9b05d6cd82359e2c6cf1635a74b05d9b1b3609b3c59cb1cb3582ecd8d9b0419ad3c59e2c7a6b42cec58302
  decide +kernel

theorem part_lllllrrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d39b1b4366e1ca6cd8e5c8366c749b363c90db26738d931371b1cd8736368dc6c1cd8e9d0dc73a0d9b1d6c4ec86cd8e9d501cd9b0f360d3761b361cd9b06c366cd869ad8dc366c340d98d59b1b8a6cd8e676385ce886cd3a74535a763b0e92d906cd3a93c8736c368d6934dd1c6c6b249b363a5ae48d9b0eb4760d9a75a4e86e707a63b035e31ce3727701ab64d721cd78c366b9906c7b0e3c63b2766c1d4eb40d59ccd0d5db0bc46ce669a831e3c3cc76c0e9c35cc6b433a9d87269d8b935a1068
  decide +kernel

theorem part_lllllrrrlrrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b68d8e6c35a6cd86b91b8d8369b1a6e8d86cd8d8d4da6cd86ba40db267a6b609b8d934e6cd366c11b64ce9c6c98363b1c763c1cd8ec3746d1b60770b4ed685e23b4d6c17709b8d9b1b360cf4d6c1068d9b1b361b5a474d6c3686cd366c368ecd1b06cd6368d94d9b1b361ad2d9ce10d66c6b1b29b36366c355cf0e62073534db66c18d99eb423669ce1b269ad8d93681a7363b0e6c78369ad86ba47361ab536b48ec0f585a78b46e5cc366c6cd8339acd9b04eb46cd366c19db360830
  decide +kernel

theorem part_lllllrrrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrll part_lllllrrrlrrrrrrlr

theorem part_lllllrrrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ace58f62791ed13839b1d86cd8ec17368d8e6c35a6cd86b46d8d82366c74cd872e62ec71b63c10d9b1ccd86da368db0ed51d82d66b1b4b591d8755a3b046b3663c665d8cc83e98bb13a961d96a1d9b1c9cd8dd06cd3a4d69d3a04eb935c88753a8ecd8db0ec7609d9ce1d8763b041d38eae93ce0e9d827a64367b1993d8cc80
  decide +kernel

theorem part_lllllrrrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrl part_lllllrrrlrrrrrrr

theorem part_lllllrrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrl part_lllllrrrlrrrrrr

theorem part_lllllrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrl part_lllllrrrlrrrrr

theorem part_lllllrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrrl part_lllllrrrlrrrr

theorem part_lllllrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrl part_lllllrrrlrrr

theorem part_lllllrrrlr : start.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrl part_lllllrrrlrr

theorem part_lllllrrrl : start.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrll part_lllllrrrlr

theorem part_lllllrrrrllll : start.l.l.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b368da6d0d9d1ad0db16e26cb4366c6b4d721b4da369ad06cd68b66b44e6c5b620dc6e16b8da2738b9c46d2d9935a1ad35a39c71ce1366c5ae35c2359ac5acd26cb640
  decide +kernel

theorem part_lllllrrrrlllrl : start.l.l.l.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x770f1b30e78d0e7473398ec71d3a0739b4369b586e06d6c6b60db86e30367a7439c686e3b86cc1ce70f8c6ba61ce3731b0db1b399c81b3568d66b0db1b03736c1ce366cc73366c0da6b473a00e9c66ec70db63b0399e63a1d8db8d40e791b398d9d3807363a5c9ad0db46b4d8371b391acd68b59b2d1369721b39c8da5ad49ad01b39c36d3b06da1ced09f18dd8f03b1d986d6c7580366e1b34dc739072d34d69ac366c6d619b4e26a9b63336c746395cc803cc791dd0f1a3c721b8e6c39c36d876c6b60d9b078ee841b6d8d6c1db40db1b386d8d1cda35a70db1c835d3cc3674c6ce9d036d8d7301b636c371ce61cdb035a6c6cc72ba66356a356a6b400
  decide +kernel

theorem part_lllllrrrrlllrr : start.l.l.l.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x738e6731b360e71ba39c0ecd8e6cd1cd81e71b5680e673636c1b371b075a733983b3636b00
  decide +kernel

theorem part_lllllrrrrlllr : start.l.l.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrrlllrl part_lllllrrrrlllrr

theorem part_lllllrrrrlll : start.l.l.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lllllrrrrllll part_lllllrrrrlllr

theorem part_lllllrrrrllr : start.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8e39c6e1b360e71ce39c366c0ecd8d9b0d9ad1b35a0766c6b476366c3b1ac035b63b06cdb1d81e36c3b35a1d83b38e69c80db361d876d0d9b0f1b0739b46b43b36836d8e5b06b4d9b0d721db436c6d01db38d9b03d6c0e6d1b31b6346da35a70ec683973c8d9cc6ce9c0ed8d6c0735a35a6c36d1b30e6b472da4d687368d69c01ccd8ee1c736383c5e2e4e5a1eb983c36c69e278d3c40367386ce369b06cd68b66c4d996c86cd8d9b4369b1b3634366c5ad89b32d641ccda70d96ce2365b26b435b386ccd991ab5935a80
  decide +kernel

theorem part_lllllrrrrll : start.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lllllrrrrlll part_lllllrrrrllr

theorem part_lllllrrrrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7c9e4339c6dc3706d8e70dada1cec06d363789b90d9cd86b4dcc676206ce8ba71365b21b398e669ce34366c6d368738d9b0d672e40d69ad16ad35a26d8b7106ed0f0f5a1c36d686ec1bad0dd039b36c6b60c737368473a6b46ce63674e04e735b1b36087370de0e6c6cd8f419b36c709ad358e674c75a82d9b363840d5a9ab50e66c6cd3661cec4dc8e79b426e4371e1e38798bb13ad3176206ccb564d96c80
  decide +kernel

theorem part_lllllrrrrlrr : start.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b63b0e6c6d839b1b61b3639b039c73361ce39a6d03996ce2738b9c4399cc6ce36c7073398e71b4e0733670d9c6e360d98366c6d86cd8db06cdc366c3673a1b360770d3c63b686788dd36869d8d1cd9b1b360d3b68681ccb99356a1e33c4e6c71b638359b1cd363c69a0d6cc7336610
  decide +kernel

theorem part_lllllrrrrlr : start.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrlrl part_lllllrrrrlrr

theorem part_lllllrrrrl : start.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllrrrrll part_lllllrrrrlr

theorem part_lllllrrrrrll : start.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce3b1d839b83cda84f273a661e9c39b341b9e0f0e6d984da6b4d5a8d6a343cc79c1b63b0f31e0e6d81cdc35ac6cd5a1ce01ba7330d9bb0d8e6d84d5ad1b1c81d36d86d1ce88d9cb4d1b4d6cd16b526a08da669cb31ce362d4d50
  decide +kernel

theorem part_lllllrrrrrlrl : start.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4b64d4d7386d361b2d935a0e5b16c9a9b2d92d9c64d696b20
  decide +kernel

theorem part_lllllrrrrrlrrll : start.l.l.l.l.l.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7c369ad86cd836d8db039d8cd8ec787306cd8d9b0d9ad076c6b60d9ad1b603d3b06cd8d8d6877436c6c6b41d3d8e0e6c761d8e1ad36c3ac760366c73686ccd983d1e3363b1e1ce06cd8d8d6cc037467c63e70ec0ecc7998758ecce700f91ce3a76601b35a39726b439b46b4d8366b646ad62d969ab44e5a1cd68e5c9ad01ce3783793ce06e874ecc27b18de63b03a76661d3cd00da6d62e4d1cd68e5c9ac1b3535a6ad16b526a39ad1ad62d66ad135a00
  decide +kernel

theorem part_lllllrrrrrlrrlr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e4d9b1b1b23d3b06cd8d9b0d69b40f3c1e1ceb09b398dc36474f8c36c761d8e1ad36c3ac760366c6cd86b4d680f26cd8d479e0f0e76139b61ba1b20e9ba760f90e9d846b536b17268d9a9b3366365c8b65a93504
  decide +kernel

theorem part_lllllrrrrrlrrl : start.l.l.l.l.l.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrrrlrrll part_lllllrrrrrlrrlr

theorem part_lllllrrrrrlrrr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad3730d9b1c9b363c780e76683b34d66a13731d86cd8e70e71ce06d8ec366c738738e701d9b1b361ad366c369ad03acd68e6b31cd9a00
  decide +kernel

theorem part_lllllrrrrrlrr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lllllrrrrrlrrl part_lllllrrrrrlrrr

theorem part_lllllrrrrrlr : start.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrrlrl part_lllllrrrrrlrr

theorem part_lllllrrrrrl : start.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrrrll part_lllllrrrrrlr

theorem part_lllllrrrrrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x74ec3ccd1d9ad03a796a0e9da44d4e6c78e3cda1b6c0ec6e1d6b437603a746db13721d3a36c9b640d43ad9363651da6d1b62d6c41d96a69ce28eb36399cc5b3620765b28ead941b6c71b898db3c3669cd839c3a7a44c25e69d2db10eb5c83acd9b16cd887b2d9039b3366c5b235b2d906d6b4b6475680d9d36c36731ba0cdd1b3637061b8e66d8ec1cce61d3a3d89f10ec9ba76105ae6366c399d3a1d63e2d021b335b1b1b899b6363747a09b36363a7a44b66c6c75a3d8b90eb410350
  decide +kernel
