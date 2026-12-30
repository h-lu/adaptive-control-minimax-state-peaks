module

public import PeakReview.Proofs.MixM6.Part0007

/-! Mixed root 6, leaves 141091 through 158601 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrlllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b2e9c4d97322d9b16b4d89b4d8b65ba26b444d9ce1ad856ccd9b0e71b360a3573689ae46b2da6ad44d9788753a8d9a656ca15ba2f135a369ab51735a89e2e435a9ab645b4d6c89b68b6d11b3663666d82b5b1b3366c14da9ab51735b0a0a6b36356a6c3a9d1ab50ad9b1acd86ad4d8e5729ab414355ce374c9b643673829aae679386ce7051ad3a9973232ea66b535b2174ce9d426cb64d96c8d96c9b2d90b5b26cb51ad9365b211ec98bd24e71b1d85738d8ec284b5a6cad4673c2d93696da25cb923a9749ccd8e8ad65050
  decide +kernel

theorem part_llrlrrrllrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrrrllrllll part_llrlrrrllrlllr

theorem part_llrlrrrllrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad698
  decide +kernel

theorem part_llrlrrrllrllrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3670d9c6cda0ae66d361b38d9b414d6c6cda7056b6366ce0a366d1b361b36366c16cda366d0d9b189ad335a6b435a6b46d35a0b5a66b4d686b4d68d91139c6cd87339c16ce366c366c627335a6c3673a0b666b4d86d36369ad045b36363663366c66c6366b46cda1b36319b4d68d9365888d9b3873366c1acd64d9a6c874d730d6c6cd98196cd8d9b0d9b1b360d969ac399ad386ce366d06ccd993665b20d89b3366c366c6cd8366c69ac35cc6cd9c1b3668d9a6c835a2d9b1b1b31b361b38d9b0d9b1b360d96a6b06b910
  decide +kernel

theorem part_llrlrrrllrllrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36392d9b1b384d99b361b36366c16ce366c366c6cd822db1b1b3866ce34d9b1b30c4e6c69c6cd8d9c317366988e67386cd8d8d9ad86cdb01ce336669b3636606b66c7383ccc1ad366366684
  decide +kernel

theorem part_llrlrrrllrllrlrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrllrlrlll part_llrlrrrllrllrlrllr

theorem part_llrlrrrllrllrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x738ae9b614d95ce28d9b3873856cd9c399b60a6d8d9cc2b5b1b36614355b638a6ae9d851ccb9c693731c5b366c39c6d82239b46d8d6c1ce74196b98e6c366cd1b3366c0e9b61ad8d9ac0e26cd8d6c6cd83746d36c0e2d66cd8e61ae370d9b31acd9b01b44395b8a6ad46d36c2b69b614e7457368a1ab9c535b8a3b1d15ae6366ce0a74e2b6c6ce6141b8b9d139722db1ae616b6366cc27368b9b444e6d173689ce2e7445b635b30d9b1b3439d1b635b03620
  decide +kernel

theorem part_llrlrrrllrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrrrllrllrlrll part_llrlrrrllrllrlrlr

theorem part_llrlrrrllrllrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7368ae6d14e5728d6c6cd69856b98d9ad3829d36c2ba6b61436c6cd9856b6366cc29cda2b9b451b335a6b4369b46d35a0ada66b4d686b4da369ad0535cc7335a6c15ae6399ad360a0e6d174d6c278b7116b98e66b4e0b66c9b36644da6b616d35b2226b6366d30b5b1b35913a6d85d35a88b99ad3686d38da6b41b336693669686d8d6d30d6c6cd64190
  decide +kernel

theorem part_llrlrrrllrllrlrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd98d9b360ad9b3873366c14db1ae615b635b30a366c6cd86cd8d9b056cd8d9b0d9b1b360a7335a6c3671b35a0ad99ad3686d36369ad050e66cd86cd8db056ce366c366c6cd829b3670e66cd82b66ce1ccd9b051b6363670b66c6c6cc4d9b1b361b36366c16cda366c366c622366cc73366c1b366c3666cd81d35b0d6c6cd9815b36366c366c6cd8366d1a6b0d9b4e1b3366d06b35a6c369a6c83273366c3671b60d9b1b361b3630d731b36706cd98d99b36032db1b1b386cd86ce366c366c6cd8366c69b3630710
  decide +kernel

theorem part_llrlrrrllrllrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrllrllrlrrll part_llrlrrrllrllrlrrlr

theorem part_llrlrrrllrllrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1caf14d6a3a6d856d36c29b8adc50dc56e29cadc51b635cc2b6c6b6614e9b615b4db0a0dc56e29ab946d35cc2b5b1ad8539d15cda28738ae7453715b8a36c6b986cd8d9b3073a369ad8190e6c5a72d1ab94e6c5a1ab5366c5a374573a29cae506b4d68e5729ad0d5ca6b47368b9b44e5e220
  decide +kernel

theorem part_llrlrrrllrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrrl part_llrlrrrllrllrlrrr

theorem part_llrlrrrllrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrl part_llrlrrrllrllrlrr

theorem part_llrlrrrllrllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrllrll part_llrlrrrllrllrlr

theorem part_llrlrrrllrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b64cea745adb1c4d6d8e22738ba9d44399d38b76389ba644d9753a20d5a8e99d3173398c99ccd99b0bb19b4d8d9b04d99b361b36366c1c3cc7986c6ccc274b92e99764c933ad19ad364d9685d68cd5b26ad9096b64d3698d69ac2d969ad91ad346cb64d96c849e98cf64c62d9c5cb4e2418
  decide +kernel

theorem part_llrlrrrllrllrrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrllrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d2ad6c6ce614d57368a35a6b196b4d968d969b36226b32d6b1acd99113d29d45cb9364cb5a6a648db1b3645b635b227368b9b445b33664d996cd88b65b326ccb66c44d6c9b2d9916b5356cc889ccd69b0d9ce22d9b326cb66c44d6c6ce645ad4d5b3222d9b16cd89b362d9b116cd8b66c4d9b16cd889b32d9b1366c5b3622d96cd89b362d9b1110
  decide +kernel

theorem part_llrlrrrllrllrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7632e71ad35a1b3a7413b196cd698d9d3a08b726d196b64db236c989cb935a32d9726cb646cb64d113d8c9eb4645b332e5c9a648d9c6b4da1ad363645b38d9b13665b226cda63666cd88b67326ccd9b1116d35a364d962d96c9b2c4d69b46cd89b362d9916ce2d9b1366c5b322273a364d62da6b46c9cb13a71b3626ce45b4d8d9b1366c5b222d9b19b31b361b35a366c366c6c365b26cb0710
  decide +kernel

theorem part_llrlrrrllrllrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrllrrrlrl part_llrlrrrllrllrrrlrr

theorem part_llrlrrrllrllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrllrllrrrll part_llrlrrrllrllrrrlr

theorem part_llrlrrrllrllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74e8d76329ba650d9ce239973689cbc45ad8d9ce0b5b1b36704da6b616d35b089ae9c4dcc8bb1c5b369c367227632d9b31b399110e99e653a86ce9c1ad362dd16e272e44db26e45d32da6b644e65cda220c
  decide +kernel

theorem part_llrlrrrllrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrllrrrl part_llrlrrrllrllrrrr

theorem part_llrlrrrllrllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrllrrl part_llrlrrrllrllrrr

theorem part_llrlrrrllrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrllrllrl part_llrlrrrllrllrr

theorem part_llrlrrrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrlll part_llrlrrrllrllr

theorem part_llrlrrrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ba9d135cc8ea71732e71365ce2274cb65cc9ab64436c9b46ad5b26d44d5d8e2835a6b986b98e99b321ba39b505b335a70da746cd88d996ce26cd8b66c4369ad986b53573209d8e8e99b389b2e710e66b635cc835a3a71ad35a1cce711b362d9b1366c5ad3621b3a6367323996cc9b38b66c41a0
  decide +kernel

theorem part_llrlrrrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36731ad836d8e83635b1d1d3a35ca6b43a71ce21d8e3a71ad3686ce7106c374e1d86c6b67389ab6435b398db20e70399b4e1b3a741b4e35a6b435a6d1ad35a06d35cc35cc7335a701b2d35a35a738b435a6b46b4d6835a6b46b535a1ad35a35a9ad40da672d3686d3a39c5a72d06b4e35a6b435a6b46b4d6806ce70db0da6d1ad35a1d3a35a6b40db1d874e35a6b4399b4e80da746b94d6a1d3a35aa6d41ad35a395b8a6ad4356a6b46e39b43c321d3a35a6b4399b4e835a6b46ad4d686b4d68d69ad101ab535a359ac6ad40
  decide +kernel

theorem part_llrlrrrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrlrl part_llrlrrrllrlrr

theorem part_llrlrrrllrl : start.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrll part_llrlrrrllrlr

theorem part_llrlrrrllrrll : start.l.l.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad4d65b322d6a6ad9136d1788d5b26ccb6645ab53665b3227356a2dad10d9a5b362738b66c45b32d99366c5b36226ad4e65b322d5a9b2d9911b3635a6c3969b1b4b94d682b66c6cd86b4d8e5a9b05366b1b34d9b056b4d99b30a0da6ad45b4d5a89cb91ab5365b322d5a9b2d9913b45d886ce64d996cd88d96cc9b32d9b10dad47356a0b665b326cd8b5a6c46ccd98d9b1b4c89ad4d5b235a9ab6410
  decide +kernel

theorem part_llrlrrrllrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a395ca6b435729ad1ce8ae6d14e572835a9ad1cdc38a6f0cae746d35b0737050d69c6b4d686b4d68d69ad06b4da35a6b435a6b46b4d882e6d15d36c29e2b7146b98d9ad382b66cc7335a6c14da6b615b4d6c286b6366cc2b5cc6cda70539b615d36c28da66b4d686b4da369ad05ad38d69ad0d69ad1b226b98e66b4d82d9b31ccd99111d36c35b1ad0e73a0ad9b31ccd69b06cd35a1b4d6c35b1b36414d6c6cd986cd366687368da6b6056d335a6b435a6d1b4d6835a9ad435cc6cd69c1b364d968286ad4d68f15b8a6b50dc56e29ab51b4d6c2da6b644f16e2235c9b16e8b6d44d689b8b9d135a2da6b61ad4d5a1cdd0504
  decide +kernel

theorem part_llrlrrrllrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad368d69ad0d69ad1ad4d6835a6b46b4d686b4d68f19435cc6d335a70733698d69c6ce20b56a6b46e2b745356a1b8adc5356a369ad856d8d730a6e2b74506f0cadd1d35a1b85371cda1b856d8d730d69ad0dc736a0a1b4cd698d69b46ad4d683665b326cd8b5c9b104
  decide +kernel

theorem part_llrlrrrllrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrlrll part_llrlrrrllrrlrlr

theorem part_llrlrrrllrrlrrlll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ba2f135a2da6b51735a89e2e44da6b645b4d6a26e8b7445ab664d996c8b56c9b2d9b1136a6ad45b4d5b2222e5c9b1736a2e6d44e5c89d35a8ba6b513c5e22d5b26cb6645ad9365b322735a8b9ad4444
  decide +kernel

theorem part_llrlrrrllrrlrrllr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b6366cc2db1b3644e6d1736a22d99b326ccb66c45b2d993665b36226b64d9b322d6c9b2d9911399ad361b39c45ccd99365b36226b6367322d6c9b2d99116cd8b66c4d9b168b66c5b3626cd8b66c44d699b3626cd8b645b2d9b1366c5b362222da6b616d35b227368b9b445b3664da66cd88b66cc9ccb66c44d6c6cd916b5356c889b3663666ce22d9b26cb671136c6b645b5356c88b5a6c6cd89b362d916ce2d9b1366c5b322733664d996cd88b65b326ccb66c4444
  decide +kernel

theorem part_llrlrrrllrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrllrrlrrlll part_llrlrrrllrrlrrllr

theorem part_llrlrrrllrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ad4d68e6d173689cb9136c9b45d8cb6c6b644e65cda222d5a9ad1b8b7135a278bc4d68b69ad85b4d6c26e2dc444d9b16b4d89b4e2d5b89ad116cd8b66c4d9b172e4d888
  decide +kernel

theorem part_llrlrrrllrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrlrrll part_llrlrrrllrrlrrlr

theorem part_llrlrrrllrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b4366c5cb93622d69ad1ad35a1ad35a35a6c44d996cc9b362d9b116ccb664d9b16cd888e5c9b1736a2e6d1397227368b9b44f1788b5b26cb6645ad4d5b22735a8b9ad4445cb9362db45b689ad139d173689cb916b5356c8b5a9ab644db45b68889b362d9b135a6c5cb93622d996cd89b362e5c9b110
  decide +kernel

theorem part_llrlrrrllrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrrl part_llrlrrrllrrlrrr

theorem part_llrlrrrllrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrlrl part_llrlrrrllrrlrr

theorem part_llrlrrrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrrll part_llrlrrrllrrlr

theorem part_llrlrrrllrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e8bc4d68da6ad45cd5a89e2e43996b535b226add11b2e64d5b22d5b2732d9b1135a9d916d356a20f1726c6d6a2dad44d687368e6b50d8b5a6cd986ad4d96cc878f410
  decide +kernel

theorem part_llrlrrrllrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3a636730b66cc74cd69b04d69b616d35b08d69b1ad35a1b4e8d69ad05ad38d69ad0d69ad1ad35a09b3663a71b3622d9cc6d33664436c745d335a743674e8274e2d9d31b3a611d3a35a6d0d9ce22d69ad1ad35a1ad35a35a6b41399ce26cb9916b4d8d9b136716cd888369ae61ae6399ad381e39b416cda635a66b4da0da66b4da1ad368d69ad0369ad86b4d9b3026cda6399ad3683699ad3686b4da35a6b40e9ad86b4d9b4c0b5a6d1ad35a1ad35a35a6b41ad35a35a6b435a6b46b4d681ad98da66b4d8399ad31ad38d69ad010
  decide +kernel

theorem part_llrlrrrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrrrl part_llrlrrrllrrrr

theorem part_llrlrrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrl part_llrlrrrllrrr

theorem part_llrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrl part_llrlrrrllrr

theorem part_llrlrrrll : start.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlll part_llrlrrrllr

theorem part_llrlrrrlrlll : start.l.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce71a735b30e6d80d6ce67360d63731c0ee31d0d999d4749a6cd8d8d9b0d69ce38d86b636c6c0ead46cb4d83671c9b34d98d99d0636666b36366c1ead41d9a68e0366ab516cd89b362d91b4b4d586b366c32d6cd1936665aa2d66c4d9b1a6cd8d85b363366c626cd8cd9b1a2d9b19b363116b4d688b55a9a5a9b363366c62d693666cd8716cc8b5a6b113565a9b32d9b18b66cd87135b3465a8b5a6c45b3595a9aa5aa235a9726b52e40
  decide +kernel

theorem part_llrlrrrlrllr : start.l.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1e8cf991f380e71ccdb1b06ccea86d31ce3371b61b360d9b473686d8db06cd9359c366b1b3580e67386d8d8dc6e06e3636c736835c69b36636700366c6cc72da4d7235a6d05acd8d9c36cc5aca9ab46b4d6826b4da6c6cc2d9aad446cb66c4b596b4936c96b486cb669b61365ad9a2365c9ad0d5cc9ab6c646cb64e5b20b66c6736316cd8cd9b18a6ccd9c62b59b361c51b2d4d5a878cec2d9b19ce3614e6c67315b363366c628d96a72b504e5b4a6ad46b535a1b2d99b14d95ad98a35a9ab505d32d6535a8b66c4d9c6736316cd8cd9b189b3366c62d999b363116b4d6888d9b19b3625b362d9ac49b4da3369ad18b55b4a40
  decide +kernel

theorem part_llrlrrrlrll : start.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrlll part_llrlrrrlrllr

theorem part_llrlrrrlrlrll : start.l.l.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab4d63356a6ad46c2d9b16ad35624d66c66ad4d68d85ad5235a8d5a9ab51b1ab5356a3685ab4d5a8b569ab5189cad4e56a35a356a6ab51ad0b5a6ac59ad35a2c46b50
  decide +kernel

theorem part_llrlrrrlrlrlrll : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd366c366c6b360e9b86366c6ccd986d36a0d66c6c9b2d91b349acd98d9b1b2366b10d9b1cc6cd8d86ccd86ce359b0d9b1ad360e9b6186b66d30e35a6c6cd26d8b691b34c0
  decide +kernel

theorem part_llrlrrrlrlrlrlrl : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7638d6ce1ce6c0db386cd9c0e71cd86ce706cd8cda6c68738cdc738366cd8c0d79c387339ce1dc06e339c7361cd8366e1b1b3634dc73803671b34db1b81acd9b06d98ea1b366c68d9b0d9b1b074d8db1ad839cd8366c6c6cd98d986b635b0d6c6cd80d9c6cd8dc1d36369b606ccd9b0d9b1b1b358d980d9b1b2736346b4d9b1c86cd8d366c6c8d9ad900
  decide +kernel

theorem part_llrlrrrlrlrlrlrr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1adcd8783c66cd9b43ce03671c736370d9c1b39c39b0d9b1a73636c03a7c61b366366ce36036c6c6b6366c1ba39b41b36370d99acc35b1b3986b4d9b01b336731ce0e9b1ad8d6c0d5b361b368d8d99b3301b3634db1a35a6cd8d0d9b1a6b36391b35a0770ce6d873686e0f1b3687706b6366c35b1b360e746cda0399a6e339873634d9c366c726d8d00
  decide +kernel

theorem part_llrlrrrlrlrlrlr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrlrlrlrlrl part_llrlrrrlrlrlrlrr

theorem part_llrlrrrlrlrlrl : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrlrlrlrll part_llrlrrrlrlrlrlr

theorem part_llrlrrrlrlrlrr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x74ccd9c6c6c6b383cc786ce3671b3606d9c35b381cd8e6c39c6e0d9b19b363436719ce366c1b366c603666cd369b81ab66c1d98e86cd8e636cd86d1b31b36039d19b398d8d8d66c1ad9b1c836738746cd8d366c68e5875a2d6b4707662d9c73875a0ead9b0c0
  decide +kernel

theorem part_llrlrrrlrlrlr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrlrlrlrl part_llrlrrrlrlrlrr

theorem part_llrlrrrlrlrl : start.l.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrlrlrll part_llrlrrrlrlrlr

theorem part_llrlrrrlrlrrl : start.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b935a8d9b0d6a6b646cd82d96c9cb51b361b2d9365ca366c135a6d1b386b935a8d9b416ad35a35a356a6ad51acd8235a5a6b4b435a6b46cd86cd8d9b05ad35a8d9b0da6b51b3609ad4d6a366d0d69ad46cda0b56a9ab946b4d686ad4d5a8d69ad046cb4d696a0
  decide +kernel

theorem part_llrlrrrlrlrrr : start.l.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ec6d83ce83c71b638d6cc6ce7036b1ad9b01d3d0d9cd8f06cd9ce1b8036ce3c6e078e3b1b1a6cd66ce0da6b6c00d9cc6ce70738d6c37186b6366c366cc6cd9b01b366366c366c6cd83b43671b3987338d9b06d3681b370d8d99b0d9cc6ce61ccd6c3660d9b1b1b31e6686cd8d9b0d9b1b360dad00dd6c6b983ce81f0ba791b3670d9cd8e076c6b601b4db0d6c6cd8371cda0d9b31ccd99c1b3366686b4d6c35a6cd80db1ad86ce6367381cda36c6b607336730e71b360da6d436731b3661b3399a00
  decide +kernel

theorem part_llrlrrrlrlrr : start.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrlrrl part_llrlrrrlrlrrr

theorem part_llrlrrrlrlr : start.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrlrl part_llrlrrrlrlrr

theorem part_llrlrrrlrl : start.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrll part_llrlrrrlrlr
