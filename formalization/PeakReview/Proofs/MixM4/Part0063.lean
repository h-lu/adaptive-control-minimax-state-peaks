module

public import PeakReview.Proofs.MixM4.Part0062

/-! Mixed root 4, leaves 1237275 through 1256751 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrrrlrllrrrlllrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3398db382d66cd1d8e1366b1b663623a66c74ce61b4b5a6d0d6c5b3621b6369c74c6ce2e9c0366c5b34e66c3a709b8dc2d66ac46ce2e98d9c5ce2359ad86ccd6c136731b38b67135b3880e99b1b4e3a61ad935b21ad35a35a6d90d69ad1ad35a0d6c9ad906ce639c3369c74c6b4e8da706d93a073363a66c366b3586cb5a0e5a6d91b66c4f06b4d68d69b641b35a6b4365b360366c6cd8793398da747930d9ad1b2d806d38e98d69d1d3836c6d84d69ad1ad3686cd8b5a6b41b636c2399d387319ad3a369c35a6d1ad3a0ec710e99b1b4e3a61b2d9365b21ad35a35a6d90d69ad1ad35a0d96b49b2d906ce6366c3369d1d31ad3a369c1b2d935b200
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrlllrrlrl part_llrlrrrrrrlrllrrrlllrrlrr

theorem part_llrlrrrrrrlrllrrrlllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrlllrrll part_llrlrrrrrrlrllrrrlllrrlr

theorem part_llrlrrrrrrlrllrrrlllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccb669b3619366c5b58c8d9b1b985acd9a3626cd636c6c435b196cd8d9b0c9b362d66cd191b362d9a6cd86c4d9b16d4c8366c6cd86d38da70d9c5ad3681b4d9b1b360738b64e716c874cd8da6730e62d69b46b4e86b4da35a6d076388d9b1a5cce63666cc3621b36366c355b4da1aad90d6c6cd8d9b039c5b2738b64399a6cd86b4da35a6d0d9b16b4d681d366c733981b4da2e71369b45b3880d9b1b63626e6c1b365b1b2d90db41b362d94d9cd88d6b1b63626d9ad01ad8ad9b1b3619366c5cd8a366b16cd366c326cd8b59ab44366b465b36366c326cad9b451ad632d9b1b3619366c5acd68c80d96cd89b2d691b2d9365b21b2d9b1365ad2365b26cb640
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrlllrrl part_llrlrrrrrrlrllrrrlllrrr

theorem part_llrlrrrrrrlrllrrrlllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrlllrl part_llrlrrrrrrlrllrrrlllrr

theorem part_llrlrrrrrrlrllrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrrrrlrllrrrllll part_llrlrrrrrrlrllrrrlllr

theorem part_llrlrrrrrrlrllrrrllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2d365b362365b3626d90d69ab46ad35b20d9b1b360d5b38c9ab651b2da64d9b16c86b535b2335b29ad9906cd9b0d9b035b274764e1ad368db2741b36366c1ae5365a3716a72dc4356ca6b51ad4d968366c6cd80d8d969b646d6c4f06cb4d68d69d906cd8d9b05b2da64d9b16c8da6c5b349ad4d9b10d5ad326b651ad9935b1720d9b361b3609b64e398da7474c3662d9b16a72d9b11b2d9b136b486b5365a365a6b66c41b36366c10
  decide +kernel

theorem part_llrlrrrrrrlrllrrrllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cd8b4d6d88d9b3626da0d6a6cb46b4b4db3620d9b1b360b56d6326cd8b51b362d9935b16cd8872b59b1935b28d96d4c9b362d41b35a366b4135b2747631ad368db2741b3636c16cb535b2365b3626d90d729b2d1cd8b5396e20d9b1b3608d9b3626d6b06d59ab0e1b2d36cd88db3627606cd8d9b05b362d99366c5b362365a9b2d91b3626d366c6d84365b58c9b362d91b6362d9b1359ac6cd8835a6cd86cd9b026d6c38bb1936c9d176322db16cd89b66c46cd9a6d84db41b362d4d96cd88da5b3626d6c41b36366c10
  decide +kernel

theorem part_llrlrrrrrrlrllrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrllrl part_llrlrrrrrrlrllrrrllrr

theorem part_llrlrrrrrrlrllrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrllrrrlll part_llrlrrrrrrlrllrrrllr

theorem part_llrlrrrrrrlrllrrrlrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1aae54e65a8d9b1b6196ce636c29ab64db22d6c6d850da6b472aec714da717638a0
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cd8dc339b1e1369acd5a86cdac1cc6cdad0e6c30dad1ad355aa1b36c1b6386d6359aad4366d83c61aad4e715cca39b1c59b638b1ad935a3366c736160d69ab51aad536715e38a0d9b1cd83569aad46d8e2bc65366c56d8e286b568d5a9ccad941d8f00
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrlrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b2d9365b23365b272d918d6d86b519b2d9365b230d69ad1ad35a1b362d69b41ce1ad35a35a6b4365ad35a0d86d63a8dac6d60e635a6b46b4d686b4b5a6b41b036c7859b638a6cd8b36c76146cb671365b236365ad89b2d918d96d61ab646c6cb66c4d96d230366c6cd835b26b645b64e89ad35a2db27446b635a6b4365acd683366b35a1b2d686366c6b4d686ad69ad066cd69ad0d96cd830732b54e715b28d96c9cb6466cb64d6c89ad9935a8cd96c9cb64607636c0
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrlrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e4cba64d6a6b4672d937230d9b5a1ad8726cdad0d6c346b4da35a6b4365ad35a0e70d6b1ad35a1b2d9ad06c0d672ad51b4e2e64d6c9ad1a72d935a30366c7360e56a6b4e8ba711b368d6c339b1b618e66b4d686ba7066cd6b0e5b0c1b356a399729ad368cd6c9d1078ec0
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrlrll part_llrlrrrrrrlrllrrrlrlrlrlr

theorem part_llrlrrrrrrlrllrrrlrlrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d6359aad4366d68398d9ad5a1b3686356a6ad478e2b994e715cca1acd5a355a9ccad507386b4d68d56a6ab50dac6b4d5a830
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrlrl part_llrlrrrrrrlrllrrrlrlrlrr

theorem part_llrlrrrrrrlrllrrrlrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrll part_llrlrrrrrrlrllrrrlrlrlr

theorem part_llrlrrrrrrlrllrrrlrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2d366e1b60d6d8cda9b46c35b3035aa732d946cb664d9ac6cd886b4d6a35a6ad41b6636e360d72d0d9ac6b4e63666c730369d86d1d8d68366b53974e06cd80d9b3631b33669b9c3606cd8d9b306d9ab990f271e6378c0ecd8766c06cd8dc35a6b4366c6ce6365b0366c738e70d9ce07366c733603671a6cd8d69ad06ccdb1b0d9b36366c035a726cd366391b36366c39371cc6ce1b36361cc1b2ba636b46d8e0d69ad1acd686cb69ad07638d8e6b0db1a6d0da701ad9369a6cd398c3c9b91ab935ac6d3800
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d362d6c9ad0d9b16cd88dad361b61b5b0e1b4db3836cd87606b6369b4366cd81ad8da0d69ad1ab5a1ad35a359ad06dac38d8b6c9b44dad871b1768e35a20d7272d1b2d36cd886b935a35a6b41b669ad0ec39c731b38e70336c5acd68e6c6d8272d9b4e8436d361d87334e71cc19ce70d66cc763836c6d3c70306da58f235ae46d960d6cc9ae46b6c4d96872d9935b235cd89ae40366c6c73361d386ce8e9c371b60d9b61cd0db1c1b362d69ad0e65b36236c71cc6d3a3b1c1b366c366d06d381ad35a35a6b43696d35a0dac761c6d9b0c6cd8d9b0e71b06b6368359ad1ad686b4d68d5ad06d98da2d6cd26b643b1c6b45cd98db080
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1acd6369d1d386d368da740db34e99b0373363a66c1ea0d9a6cd87368da74365ce81b4e99b1ce3a606b4e9c731ce8e60eb36680
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrrrlll part_llrlrrrrrrlrllrrrlrlrrrllr

theorem part_llrlrrrrrrlrllrrrlrlrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c356c9ac39c7386b4d68d69ad0db16d3680d99cc6cd8d9b0d9b1b3606cd8da6d1b4e1b368d9d00db1b19b8d8d726b06cd36cd86c366c6cd8d9c39b1b38036b1b63872d366c6c721d3398d9b1b0dc70d9b9c1b66c1cd8db41b366b4367306d8f01cad9b1b60dacd8d36c7035a6cb691ad365b21b62da6b906d9a6cd838db3618d69ad91b3661b3a3683674e1ad806cdca35b1c9ad3670e43b6387721cadc70dad1b3636c00
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrrrll part_llrlrrrrrrlrllrrrlrlrrrlr

theorem part_llrlrrrrrrlrllrrrlrlrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab65366c5b38d23596cd273635c365b1cb460d6a6ad946d365b320d9b6361b66c73606ad369c5cc86d9b0ece3660da716d389ad635a335b26e4606d8db30d6ad0eb1ab5369c5b4e20396c6b61ad8e6273370d96cd86ad906cd8d9b0db16b4da1b2db10d6c6d38e98e7474e01b38b9c64d9ac6b4d688d9b1ad86b635a26cd8d973a1b2d901b3639b0f18cd9b1b361e386399b86ce1a6ce70d9b0db1e0c3669b361b3636c1b6386cda369d8366ce8366d1cd83a7073366c399cc3936a71d8c6d368db1c1b36366c1d30371b1a736370d1b36398d9b1cd878c1b1b36398f1c39366c6cd86e386366c6cd8731b39c366e0e6c6d83900
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrrrl part_llrlrrrrrrlrllrrrlrlrrrr

theorem part_llrlrrrrrrlrllrrrlrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrrl part_llrlrrrrrrlrllrrrlrlrrr

theorem part_llrlrrrrrrlrllrrrlrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrlrl part_llrlrrrrrrlrllrrrlrlrr

theorem part_llrlrrrrrrlrllrrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrlrll part_llrlrrrrrrlrllrrrlrlr

theorem part_llrlrrrrrrlrllrrrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b53a3727135b2746d388d56ca6ad51b2da9d1b0d96c89b2e71356c8d974cc6ad910ea6e51b4cdc9c4da99b53620
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8e74366c39b1acd6a1b8db03a6d1d386e3706b535aa3996ca6ce2d90d9b466b5356a035c9b1ae4d86cb713972365b49cb640e6d46d3b06e3706d35b30dc6cd8dc8366b1b360763a398e9d1cc366c5b391b362d9cc46cb4d68e71b835a738ba635cc81ad4d996b2356d1acd8d9b101cb64d72365b26b90dc5ce26cb646d8b5a6b44d96c80
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x73668d9b1b983666c6cd86b4dcc6c0da6d86cce359b360366c6cda1b36c0d9cc6cd8e6c3c61b3670d9a6cd87363c06ce6c6e0d9b1b31cd8db039ad87386b3668d9b1b3601b336718d9c9b36390dc9b34f186b670d9b1cd8f006cd68d5a9b2d436c6cd680d9a6d1b61b36c6c1b3731b0dab581b36368d69b360d69b361b669b40738d9b0d9b06cec70d9a6cd1b63b0366c6d4e60db386c6b358d9b1b360733a70d9b80d9cc6cd366c371c1b6359ac7306da70d66cd1b3636c0dd1b1b4db1c0366c6b4d686cd8d9b00
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad4d9cc8d9b389b35a6b40da6b46b4d7320d5cc9b2b67186ccd9c63696cd8e606cda3635b26ad980d9ad3686d6b06d9b0e1ad936d3836b3a1b606cb66c6a366c5b4c8db1b16b636c741b358db31b10d5b29b2d991b2d9c8d9b16cd880d96d89cb646cb64d6c86b62d99ac4d96d88d96cd89b2da40
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrrrrl part_llrlrrrrrrlrllrrrlrrrrr

theorem part_llrlrrrrrrlrllrrrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrrrl part_llrlrrrrrrlrllrrrlrrrr

theorem part_llrlrrrrrrlrllrrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrrl part_llrlrrrrrrlrllrrrlrrr

theorem part_llrlrrrrrrlrllrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrlrl part_llrlrrrrrrlrllrrrlrr

theorem part_llrlrrrrrrlrllrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrll part_llrlrrrrrrlrllrrrlr

theorem part_llrlrrrrrrlrllrrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1accd5a9ccb50d9ad35a0
  decide +kernel

theorem part_llrlrrrrrrlrllrrrrllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b368e6c2db1b84d9ad1b35a16d8db08d9b1acd686d8d66b066cd68d9ad09b3635a6b4366c6b3583366b61b35a10db1e17389b368e6c2db1b846cd6b0d9b43366d1cd84d66b1acd61b5366c19b35a366b420
  decide +kernel

theorem part_llrlrrrrrrlrllrrrrllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b8e70d9c6b60e6c6e0dc731b3706cda39b06d8e0d69ad1ab4d9b21b36335a6b41b38d8e9c6d0d9c6c738da0d9b1b6035a9b2d46cb53671b8d886b4d6a356a6ad06d8f30db0d96ce26ccd9b1836746c6d8ec36b0366da1b606ce7136c39b358760d5a6cd91b35a6d0db80d95b38a7362d946d8d8b66c64d9b1b3621ad935b88d8d996ce326cd8b6c500
  decide +kernel

theorem part_llrlrrrrrrlrllrrrrllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad4d5a8d96a738d9c4366d19ad4d96a0db1d86d1b98ee0d6b06d3a3636c761b606cd8db0366c9b1b36386b4db2366e26d81cb64da3356ca6cb50d6c9ad919cb9c4dc8d0366c6cd89b359ad06b6366c6cb60db35a0732d4e71b362366c6d8d89b4d9b1ad806cd8cb6c6e193996cda3235734696cd8d9b0d26cd8b59b34643996ce26e3366c61b1b3634b9b1b869359ad16cd39b0c81d8ce4d9cd878770c39b16ca6cdc46cd8d6a6b643673606cd8b9b14d9728d69ab51ad8c9b35a6b400
  decide +kernel

theorem part_llrlrrrrrrlrllrrrrllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrrllrrl part_llrlrrrrrrlrllrrrrllrrr

theorem part_llrlrrrrrrlrllrrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrrllrl part_llrlrrrrrrlrllrrrrllrr

theorem part_llrlrrrrrrlrllrrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrllrrrrlll part_llrlrrrrrrlrllrrrrllr

theorem part_llrlrrrrrrlrllrrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a35a9b60da6d1ad35a0d69ab46b535b21b8d8d69ab40da71cc6d368d9c1ad4d68d6a6d0d6a6b51b2d4d680d6c9ae46d361cb64d6c8da6d0369b31b336c1b4da399a6ce6c06cd8d9b072e7135b235b626cd8d0d5b26b646cd9c636c8366c6cd81b3636c70d99b1b6360d9b60da6c6cd36c1ad9368dc9b306cdc036c73686cb706ce3359ad0d996ce30738d9c3673835a6b46b535a1b362d69ad406b9368da70e5b26b646b64d681b4da369b60e6d1d368369ad1ad4e65b21b35a369ad03699c9b4e3a61b2d4d6c8d9b3586d835a9ab51b2d4d6c80e5b26b91ad935c86cb64d96c8d6c9ad900e65a9ad1b5368bb1c5369b16d3621ad368d9c5aa72b9c40
  decide +kernel

theorem part_llrlrrrrrrlrllrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrrll part_llrlrrrrrrlrllrrrrlr

theorem part_llrlrrrrrrlrllrrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b5b0db1e0d69ada635c835a6b46b4d686b6335a6b41acda366b587360e6c6d80d69ab46b4e67321b4d68da6b41e2e4dad1ad3956a86cd6b406cd399b38399b8d8739b1b80d69ad91b399366ce03657329b2d9c64732d9b1a4dc6c726cd8e63074ec368d8e57329b2d9c6403a731b391b5b0db1c35a736361b6381adb1e0eb6c35a0d69ad1b4d6c86d8cd9b41cb9366c6c366c6d80371c5cc9b3639b0b6c6e11b36c39b0ce6c6d84d6b1ace996a1b4d6b069b4d9ad0d9b60c1ab4dc71732371c5cc9b368e6c339b1b840d9ad1cab9539572a1b35a6b40
  decide +kernel

theorem part_llrlrrrrrrlrllrrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d65b4da1acb64366c6cd86d35a35a6d4366d1b4da0366c6cd86b35a359ad90d9b46cd681ab6635a9ae61b398eb81b4da369b98035a726d391b36366c366c6ae1cc1b36366c36c7361adc0d9a6cd86cda369b4371cda00dc717326cd8e6c339b1b861b368e6c34e6c6e18d6c6b35a86cdb06e1b6366b4366d83606ad371c5cc8dc65cc9b36370d39b1b86035a72b51cab9535b26d16d8e286cd69cad40
  decide +kernel

theorem part_llrlrrrrrrlrllrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrrrl part_llrlrrrrrrlrllrrrrrr

theorem part_llrlrrrrrrlrllrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrrl part_llrlrrrrrrlrllrrrrr

theorem part_llrlrrrrrrlrllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrllrrrl part_llrlrrrrrrlrllrrrr

theorem part_llrlrrrrrrlrllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrllrrl part_llrlrrrrrrlrllrrr

theorem part_llrlrrrrrrlrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrrrrlrllrl part_llrlrrrrrrlrllrr

theorem part_llrlrrrrrrlrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrrrrlrlll part_llrlrrrrrrlrllr

theorem part_llrlrrrrrrlrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8e70f1c34db326e2d9b33c7072d606e36d21b4d732c39b506c369c69b63b0c37c8e1d98ecc1ae91b53563686b64da1cf4636398da707b8e0de436ad3366a6c366b81b33699b6380ecd8e6c39b0769b361cd81d9e4d8798e3b70d87c701b36399e63c80db35a3679383c6cd803cc71ed8e0dd381e71b0ecc3d8d9cc3c7079d873c00e659cda370b991ce639a2e64d6ac6b3656a1b4d66b419cda39b421abc7168e65a6cdb0e6c2dc71035a6b3586cd9b035978e39989b66c399ce0d69ab668d781da38e9c06e9396f8c39981cd6a39b5074e80d65cd8f0dc78361ab69d1a1ad3698d9a8de63879b1a3b306b91b539968da1cb670d721cf8636369c369b403ad1b6a0
  decide +kernel

theorem part_llrlrrrrrrlrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b3c656a3c656a6cd8dc2b9e1436b1b355aa0
  decide +kernel

theorem part_llrlrrrrrrlrlrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd369c35a6b930d6e1ba1b4d86cd8e61b370db06d35e63a0e68d9b4730d6cc6b40dcd8e1ab539b1e0758b935a6c68d9ba1cd839d1cf41ba86e8e1b53a8d5a8db06e366b0d9b00
  decide +kernel

theorem part_llrlrrrrrrlrlrrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x763639c3cd9b0dc0d9b1b366cd81b36366c1d6c3b360ed1d9b00dd8e3c61cb4e9c798ecd81b3a9e38e606e370dd600ecc7c873636c3b5b0dc06cea7638e700d6c6c5ad8d89b3359ab4365b30e4d96d6872d9861b6366c366d83c636c6cd86cdb068d5a9ccaf1946ab5635b1b1a69b363634c1b356a366ab541b368db06b4e55ca8d59ab1b63634ce66c672835ad1b355aa0db1e01ab4d99a5b33236c6c5b63626cd9ad0d70f1366cd686bc1c81b39674e30d9b80
  decide +kernel

theorem part_llrlrrrrrrlrlrrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ccd8d9b1b361e360dc761b386cd68d9ccd0d9b1b360366cce4d9b3366c1d86b730e0359d986ccd8dcd86c1b66683665b326cdb0e6c34d9b1cd8686b34d9b46cd6c86cd86ce0d69a6d368d6cc9ad990d9ad0d9c06b4e65e32356ccc6ad9c6035a9cae5478ab6c71a4e5b26d16cdc36c3c486e369cae540
  decide +kernel

theorem part_llrlrrrrrrlrlrrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrlrrrrlll part_llrlrrrrrrlrlrrrrllr

theorem part_llrlrrrrrrlrlrrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x72cd5a9b8cb71c46c6ae5366c6c69b36c3634361b68cd5a9839e1d63b3606e873e0e1ab39c5cc8d5b9c3631ab6c6c436b1cad4366c6d80
  decide +kernel

theorem part_llrlrrrrrrlrlrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlrrrrll part_llrlrrrrrrlrlrrrrlr

theorem part_llrlrrrrrrlrlrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72e790e7660da6e0da6b46cc366cd86cd83726f30f41ce46ce98e61ad98d720f2771c1b36366c35b1ac1ad366c7383969b8e6c366c0738e9d0d9d86b36c6c06ad3997323665cc9b36370ce6c6e10d6ad1ad39973206e35a6b50d9ce078e3a78e1ad683cd8db0771c1b9b1b60ecd6b436c0396d3878f0ee387c80d6ad1ccb536c7178e21b4d5ab40d9b3586cdb00
  decide +kernel

theorem part_llrlrrrrrrlrlrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrlrrrrl part_llrlrrrrrrlrlrrrrr

theorem part_llrlrrrrrrlrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlrrrl part_llrlrrrrrrlrlrrrr

theorem part_llrlrrrrrrlrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrlrrl part_llrlrrrrrrlrlrrr

theorem part_llrlrrrrrrlrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrrrrlrlrl part_llrlrrrrrrlrlrr

theorem part_llrlrrrrrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrrrrlrll part_llrlrrrrrrlrlr

theorem part_llrlrrrrrrlrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d93b6478768f05e4e71e385b9ab51b6a08e6cbc6b8e843a6ad4735a823738e70b6d991e1b6a3c10e9d8f0cb56ca6ad9446e715ab653a8838
  decide +kernel

theorem part_llrlrrrrrrlrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad4b6569b2b50da96ad9688
  decide +kernel

theorem part_llrlrrrrrrlrrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38ec371c39723726c72ba730738dd26c1b4d6b439b41b38ec371c0da747526d8d8d6a740d72e46ce69cc1ad8d6d06d36b4366c1cdcc8e70e6c6e06b633a639c9b36390e6c6b86cd8d1ad8d9b1b2d80d7274ce9872e4d9ac6cd8d035a732d4732d4e6c6e16e3886b568d69ccb503793927663936636b61b8e1b71c39c06cd8e65e63936606d4d6732d4366b580736370d5a9ad4366c6d86cd8db00
  decide +kernel
