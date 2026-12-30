module

public import PeakReview.Proofs.MixM1.Part0002

/-! Mixed root 1, leaves 59021 through 78452 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2e93635b3626e435d1b1b8d86b61d6b09ad98b46cd8d8d9b0ead3684e67387475a20cd6c5b53a36b62a6d08d65bc33c635b06ad62db19ae6311b363a366c4d66b16cd886d9b136b6235a5ad26b4b41ae3671b360d99b16b98cdc63a0e66cd1ad686cd8b66c436cd3a1b66c46b2d935a5ad206ad586cd8cd98e8d666b135a66cd345ad588e7166b4a366c5d274a6b2b0d9c6cd86ce26ccd634da62d66c46ace7146b4b5a4d9b16b48d59ca09b5a4ce953668d6a5d3369c269ab58ba4c6e93350b55a6b58aad4435a6b5a5a466f2474cd8d939e466c8b556cd2d1355ad345d20
  decide +kernel

theorem part_llllllrlrlrrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad98e956cd718bd130cdae988d6976336c626d691acd62d5ac4ea51ba4cd69586b4b6c66dc313a5d33a62359ac5b3626b358ba436cd89e91ad2d69341d1ad64ab4cd9b19b36316b649ad529ad8b4c74aa26b34d9a6a2ea435a6ab669a2ba50
  decide +kernel

theorem part_llllllrlrlrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llllllrlrlrrrrlll part_llllllrlrlrrrrllr

theorem part_llllllrlrlrrrrlrllllll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ad62e93a535a54d4d66c6b46b626ad62e91ad2d935a51ad2b350
  decide +kernel

theorem part_llllllrlrlrrrrlrlllllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6638d6cc6d0db31c6b6636835b1b1b36366c1b366c6ce06d8e3669c3666d8c1b638d9a6cd0d6cd8e7036666ccd60369c6cd87339c1ad98db30d9b0dc9d1ae0356a6c738b9c4d6c5ad88e56a738b641b3639c5ce31ab506ccd6365b21ab4d8d59aa366c6cb3560d65ab41ce2e7137172366c3a566b8ac356a732e646cd86b6335b13a5a39c5b89b8a0d65b33583956a5ab4e53668d68741b36366c6cd8366cd83668d9a6a9ad6870d9a6d1aab51b3636366a9b341ad1ad5920
  decide +kernel

theorem part_llllllrlrlrrrrlrlllllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3636366c6cd83666cd8d9b036c71b3386ccdb18366c6c6cd36686cd9b1b381accd99ac0d9b1b1ab5394d9a1b3636366c6cd81acd33669b1ad06b34d3669b1ab50ea0d6cc6d986cd86d936a35b06b5a635b30d6c35b510dc5b89cb91b35686cd695872b94e716e2366c35a5ad26a738b64d7141acb666872ad2d5a729ad1a89ae54cd65c99ab4e51ad0ce91b34d68e55a8d9b1b1b36535a0d68d6ac93556b4d4c50
  decide +kernel

theorem part_llllllrlrlrrrrlrlllllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llllllrlrlrrrrlrlllllrl part_llllllrlrlrrrrlrlllllrr

theorem part_llllllrlrlrrrrlrlllll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llllllrlrlrrrrlrllllll part_llllllrlrlrrrrlrlllllr

theorem part_llllllrlrlrrrrlrllllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d9b1ad0dad6235a69ad26cd2d690dad266cd0db36366c1ad66b11ad2d6935a5ad21b66c636b62366c0
  decide +kernel

theorem part_llllllrlrlrrrrlrllllrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x736c3c366d360e6cc6cd9b074d9b360738d8d99b31cce603671b361b4e366c1b670dcc366c35b31b661b36036cd86e64e56a6b8b9c41b636ce65ca06cd69ad06ce716b89b50dc5d274b366d16b48366ae71361ccb9c4e66d866b49d38b66d840d9b1ace359b01b636a6cd8366d8366c366c6cd8d9b06b366c1b360d9b361ccb9c4d9b06cd6c357326cd81b361b3635b0d96c9ccb646cd8366c6d1b356a366c0d9b00
  decide +kernel

theorem part_llllllrlrlrrrrlrllllrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b68d9b360e9cd6c0d99ccd98d9cc0d9b361b35726c1cd98d9b53607339c3671c6ccd6036ce1b986cd86b698db30d9b06b66c35b360d9b0d6cd8d86b6c706b3580d9b2ce5b21b2d36b89e906cd9ccb0d5b89acb9c4d6cd881acd99ac1ab35b8b90dc36c9acba4d96e21cb36b4a0e9ae41b366c3997389b360d9ad86ae64d9b0366c366c6cd8732e64e716e2366c1b3636c3566cb646cd81b360d9b361acb366c1b366c39c5b89b3606cd86cd8d9a3959a8d9b1b361ce2dc4e5366835b00
  decide +kernel

theorem part_llllllrlrlrrrrlrllllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llllllrlrlrrrrlrllllrrl part_llllllrlrlrrrrlrllllrrr

theorem part_llllllrlrlrrrrlrllllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llllllrlrlrrrrlrllllrl part_llllllrlrlrrrrlrllllrr

theorem part_llllllrlrlrrrrlrllll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llllllrlrlrrrrlrlllll part_llllllrlrlrrrrlrllllr

theorem part_llllllrlrlrrrrlrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b66c38d9c6b64da0db31c6ce35a9b40da71ccd9b0738d9cc0db361c6d361b5a38d9b072b94d8d96c9d2e91cad4e71720d9b1ccb66395ca0d99ac72d90d59b1aad51b36356a1ab581b6638d636a71b0d9b1b35636686cd9b06cd86b4d535ad0e03b31d98798e86d9b0e36d1b0dad1c6d8d836cc71ac6d4e360366c6b46cd8e1b3635a35b11acb64d69721b34b935a536686b6366c6b435b1b3635a0d5ac9b50d96a6cd2d691ad80
  decide +kernel

theorem part_llllllrlrlrrrrlrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d9c3e27439d1e1d8ec39c1b38d9b1b0da71b3636036c71b361cda2e6e1b8366b4761b06cdb0dab1b2d65ce20db1b4dab503b1d8763b0366c6d8db06cda6d81b33986cd98d9b1b360d9b3366c0e6680f389e4f21d3c98e6d87873b0e706db0e358db31c6c03b31d686d9b1b341acb5935a5ad21d8cdb3630d9b074ec36cd8d68356b26ad64366d9a46cd80
  decide +kernel

theorem part_llllllrlrlrrrrlrlllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llllllrlrlrrrrlrlllrl part_llllllrlrlrrrrlrlllrr

theorem part_llllllrlrlrrrrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llllllrlrlrrrrlrllll part_llllllrlrlrrrrlrlllr

theorem part_llllllrlrlrrrrlrllrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d2e93399ce1d1b3989d2c36b94a674ba4e669ad361d46b962374a0
  decide +kernel

theorem part_llllllrlrlrrrrlrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b70e719cc39ace70371ac6e360db1d874e1b635b0dd277207337460da66ce1d1d33b1c3a1b64d8e6c9b0d5cccdc46ad50d9b1ae4dca35c9b503a71a6b635a3a60e56d1cad1d272ce4d8d5c9b0db8b46c1ae9603a5a66cd8ce6358746adc63a1b3d2966d99d236a391d1d4836e1c6e370e706e36c36ac6db20db1b6359b036d86e8735b0db601cd8e359b0db4d68761b9c3cd06cdc60d9accd98761b3635b1b435a6cd81b58d8dac6c365d26adc46cad50d9b1ad371c368d66c9b035b1b4726cd8d9b0da70072cdc70d99a39c7337183599b8d839789c6c6ada63b2d710da706b71835b172ec626b9c7835a3ac70d66b1b668d8395d8e390dad2999b2b9c71ad235728f4a47500
  decide +kernel

theorem part_llllllrlrlrrrrlrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llllllrlrlrrrrlrllrll part_llllllrlrlrrrrlrllrlr

theorem part_llllllrlrlrrrrlrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79396e3836e1c73639c1ce38d9b361d8366c6cd6366c0396e386b366c1b398d68e71cc356cc35b1b34e534d9a6cc1d6b203e26e5d88762e66c35d626d366b3580372e6386cd8d68e9ab99861b3a51b3b0e5b361ad35a639ac0db26b4e3ac40
  decide +kernel

theorem part_llllllrlrlrrrrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llllllrlrlrrrrlrllrl part_llllllrlrlrrrrlrllrr

theorem part_llllllrlrlrrrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llllllrlrlrrrrlrlll part_llllllrlrlrrrrlrllr

theorem part_llllllrlrlrrrrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e64f3235b68db09db1d84369c6ccdc6c35b306d38d99b31ad606b6636cc39b1c6cd361b4cdb1b035b31b91b4cd63666cc079c335ce183ce3a70799d381cb69b0e9c6ccd9a35b3035b4d8738d96cc6b580e9d86c0d9b19b36361b2d9b1b06ccd98d9a3669b346ccd606cd8cd9a6c365b3630d5a66b3535a06cd8cd99ac366c66cd360d6ac36666a6cd3366684763361b636366371b1b30d5ac36666ce347435a66ccd8d617548e71d1b26e286b6636366c6cd86ccd61b36366c0d6c9b1acd4d5a35ad0366c66cd8d86cb66c6c1ad35356a6b41b34b669c356cd308e99d8c366726b46b3586b34d8d5ac1b34d8d98d9b1b1b30ea3669a6cd8e44738d9b0f0e71680
  decide +kernel

theorem part_llllllrlrlrrrrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7ca3ec7610de1e1ccd731b41cda39d0e71b86ccd9c3666cc079c3ce0f386b9c03e71d381cb5b360dc786e38d731b603c9e7074f38035b34e66c1b8cdc6e0e5b8d8366cc6b9873366c35cc0738d68e66c7339c1ce38e67381d3369d01e70f383ce1e06cd68e6c6c736361ccd9835a5ae635c36731ac3a0d9b1b361b36366c1b363a366c41e71b1cd835b1b1ccd9b0d9ce0d9b1cd80e71acd9a1ce339c6c39738d835b1b46cd98d680f38761e70f30366b46cd8e63666cc1ad3a366e1cc6cdc3986ce606ce366c39c6cd8366c6b61ce3a00
  decide +kernel

theorem part_llllllrlrlrrrrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llllllrlrlrrrrlrlrlll part_llllllrlrlrrrrlrlrllr

theorem part_llllllrlrlrrrrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7c8f38f074e838eb99b0771c730db1b1ce366c36e0e6c6e01d3ce0e9d81d93b360db1ccd8d9b0396ce1ad9c1b38d9b0e71b3601d4ece360e9d0e9b33671b3606b99b3835ae600e71cb69c396ce0e9871ae69a6c39731b1b36366c371b0d9b1b36035accd86b536366c6cd86cd1b363580dd1b0d99b361b3366c1b34d6359ac3669b1ad81ad98e8e71b361e03b336361d669b06c6ccd9c6cd83666ccd9b03ad8700
  decide +kernel

theorem part_llllllrlrlrrrrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrrrrlrlrll part_llllllrlrlrrrrlrlrlr

theorem part_llllllrlrlrrrrlrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6e370f1b8399d3836b1d46d70da86366c6e361ad873398c39c786d8e39d0739c36e0dcd86e703ae606e370e70d9cc3a71b63a183667361d1e3371e0d686cd8d9b0d9b1b360d9b1b36366c0e9b4726d8da3a6c0d6c6b46d31b36366c35b1ad06b581d2e936c6d1c9b36366c371b06b946ada66886e38d98dc6e1cdc1b360d9b1b361b361b6368db1b4399ce06cd8d9b0d6c6b4371b1b3635a0d69ad03666c5ccf1c26cd8dc6b0da6d0e71a736360db1ad1d31ad8d68da6b06b600
  decide +kernel

theorem part_llllllrlrlrrrrlrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x79d8783b1c6e639cd83b1ce6c03cf0e1b9b0db0e6b61b3686d8e6d8072d9b361b360db1d86ce366366c6cd83669b3636700371c6e370e6e0736371b60d9cdb039ad86b68739b0e6b601ce70f0da66cda0db361da61cd8db35a81b335d1c0d9b361b361b36366c366c6b60d9a6cd81b3366366c6cd835a6cd8d9b035b1ad1d31b36366c35b1ad003ce760e7072e736c1ce0e5b366cd0d9b01e71e0db1b1ce6c39b360ec6d80f36386cdb0db60e6d86e1b8db80762d9b346cd8366cd1b61b363670d9b1b360d9a6cd800
  decide +kernel

theorem part_llllllrlrlrrrrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_llllllrlrlrrrrlrlrrll part_llllllrlrlrrrrlrlrrlr

theorem part_llllllrlrlrrrrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x78f38c6e719b36303e0e71c73339c7381cb6c6c6c39c786cd8ec1d339c369b46cd1ce366c01d3c78738733983671ccd873398d9b1b346cd83a6ad9a68079c636ccd9b1835ccd1d68e5d26cd8d9a6c00
  decide +kernel

theorem part_llllllrlrlrrrrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrrrrlrlrrl part_llllllrlrlrrrrlrlrrr

theorem part_llllllrlrlrrrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrrrlrlrl part_llllllrlrlrrrrlrlrr

theorem part_llllllrlrlrrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrrrlrll part_llllllrlrlrrrrlrlr

theorem part_llllllrlrlrrrrlrrllll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd9a35a366c6cd1b3583ac8d6ad24d5ad4c53659b2d5a15d4a3a9568d9b1ad86cb64d36686cd8d8d9b2d46cd81b34cd9a6c6b41acd8d3669b1ab50ea1b335a35a366c6cd1ab350ea8eb2472d9a68d6d8e0d6c356b51355cb5451ae54ce97499b2e4e51ad0ce93a94d55ad353150f4aa8
  decide +kernel

theorem part_llllllrlrlrrrrlrrlllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd9c35cc366cd86cd9c0d7272e60d7466cd6c3707a0d99b361b366c1b361b33669b0d96cd8d8356b06ccd6c3666cd8359ac365a9b2d668740d9b9319ad272cd9b0eb0dc9b361ad9726835b0d66a5b34d68d613a66b663a1d1d4839ad86cd9b0735b0d9b3606cd8d671b33581b366c366d0d9b361b395b0356cc74b6c606b66c35b360d9b0d96cd8d86b66c6c1acd60d6cd86b66c1b361b2d9a6c365b36360d5ac06cec9c38da72d93b886bd260e9e4399aea318d9b361cb366b41b366c39c5ac9b3606cd86cd8d9a3959a8d9b1b361b8b64e5366835b072cd9b0ec369b361ad660d6c356a5b34d68d440dd266b62b51ac6d6c4dd2366c66b49ad8a366a0
  decide +kernel

theorem part_llllllrlrlrrrrlrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llllllrlrlrrrrlrrllll part_llllllrlrlrrrrlrrlllr

theorem part_llllllrlrlrrrrlrrllrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab62b53a54d366c746b626ad629ad2e4e9474ab50
  decide +kernel

theorem part_llllllrlrlrrrrlrrllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b66c38d6cc6d0db3471ad4da0d9b1b1b356a366c1b3366c1b638e670d99b8c1b3636366a6cd0d99b360d666ccd60369c6cd8738d9c1adb18db30d9b0db26d91ad03997326c6b4d6395a9b38b906cd8d96cc72b506ccd8d6c86cb36356a366c6b435a86b8b593a5a356a6cb90d9ad2b0e5729ae2d711b3561d2e4cd9c5c9ad28365b330d696ab5358c46cd8d9ab46cd0d9b360d9b0d69a6b51c3669b3472ad46cd8da3569ca6b41d1d5920
  decide +kernel

theorem part_llllllrlrlrrrrlrrllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3636366cb646cd83666cd836c71b386ccd98366c6c6ce536686ccd9b06b2d99ac0d9b1b361cb9336686cd8db0d96c9b2d91b3606cd33666c6b41ad358d3669b46ab50e835b6386d986cd86d936c8d686cb669b0e5b36360d6c356b510e5d26732d9371686ba561ab64d65ac8d9b2d4366b8b93a506b591acb566b189ae54b59b8b4e51b433a46cd3668e55a366c6d86ad394d683a3aa93556b4d4c50
  decide +kernel

theorem part_llllllrlrlrrrrlrrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_llllllrlrlrrrrlrrllrlrl part_llllllrlrlrrrrlrrllrlrr

theorem part_llllllrlrlrrrrlrrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_llllllrlrlrrrrlrrllrll part_llllllrlrlrrrrlrrllrlr

theorem part_llllllrlrlrrrrlrrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d96cc3d0dad88d9b1b1b34c6cd8e35a4359b3543b38e61d686d9b1d06b4b5a4d9a6c6b48758cdd2366c0
  decide +kernel

theorem part_llllllrlrlrrrrlrrllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b38d9b0e71e1ce39c39c1d8e36c7039d1b36c1ce6d81d8ec3b1d81b35b0db4366c6cd8366b661b5a1b36366c0366c6d8db06cd9b606cd86cdb0daa6cb59cc60d9b4dab039c738738e70366b46cd8d9b06cd69b3606b41b56372d4397631bd20db1b561ab59cc6365b5d103b19d8e836c6d86cb639c5b06cdb0db1ccb606cd8d9c1b36366c3997326c6e2d9360d99b361ab363996c9b03669b300
  decide +kernel

theorem part_llllllrlrlrrrrlrrllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd6c36d0d9b0e71b36c1ce6c1ce39c39c7381b366b0d6cd8366d86cd80e6d86d8db073a36c6d81b63a3b47606cd9b0d9b360d9b1b360d69b33661b4d99b306cd8d9b00db1b61ab6365b06cdb0db1ab606cd86d58dcb0e5d89b4369b561ab9cc6365d8c0e669ce360d9a6cd86cb3658dc59b2c1ad3668d9b1b2cd9606cce41bc4d8d8dcb1bb21b4c3674c36c6d872d8db2d41b636c3716c72d81b36366c1b363668e569b0d9b1b361b8b64d8e568356c80
  decide +kernel

theorem part_llllllrlrlrrrrlrrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llllllrlrlrrrrlrrllrrrl part_llllllrlrlrrrrlrrllrrrr

theorem part_llllllrlrlrrrrlrrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llllllrlrlrrrrlrrllrrl part_llllllrlrlrrrrlrrllrrr

theorem part_llllllrlrlrrrrlrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_llllllrlrlrrrrlrrllrl part_llllllrlrlrrrrlrrllrr

theorem part_llllllrlrlrrrrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_llllllrlrlrrrrlrrlll part_llllllrlrlrrrrlrrllr

theorem part_llllllrlrlrrrrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6e98d968e6ce60e9b36661d686b636b350356cc752ed18399a66ce635a1ad46b535666cd35343d035b26ba919d2d0ec5b6b0d86d8d8d9d1ce06e70e66c366ce60d99b8d83599cd86cd8d9a35a6a39c6cd8d9a074d56cd4d01b33668e9c74e0e9e4356b4c7474d5ab220dd299cba4e5cc5c8d835d2d316b526d5e52c51b1ce336358d6731ad8cd0d6b30dc66d38d86b43a5e49b57236a39365a6d46cad87594c35ca35794b10e9749ba941ad4f20
  decide +kernel

theorem part_llllllrlrlrrrrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llllllrlrlrrrrlrrll part_llllllrlrlrrrrlrrlr

theorem part_llllllrlrlrrrrlrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce366cd86cd9b06c39c6cd6366cd08e9c6d358d9b34361ce356b10d96cd8d872d9b1b06ccda35a366c6c6ccd81b2d5a35b34e0d6ad21b2d668d96cd360d5ad30d56ac4738e70d39c60e5cd9b0db609adad86d8473366cd87366c18e673536b421ada636cc39b1b1b34d86e38e6c6c0d6cc6d986d38d63666cc0e5b36361ada61b33635a366c6c6b3606b5635b30d6ac836738746cdc303666c6b46cd8d8d66a1d1ad5926b5a4a6b1d52ac6cd8d8d9a6cd0d9b19b3635b035a66cd4d6836699a9b363359a1d0d99a6b1b336359a85d5923b19a359a6734d8d619d49d529ae2a0
  decide +kernel

theorem part_llllllrlrlrrrrlrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce3b370e6c360f2738d9cc6ce707303b1b5a1e36d0738dc366c6d86ce366c074e6b0e9cd983666cd1b4cd6c74072e70e71d3a0e71ce1ce3a7403db1d846db9c36e0d073b439d8366c6ccd9c399cc0e9b661cdb21cd8e6c366c6b61b3366c03ce1cce7079c399d38039c746cd8d6cc371b1b39b03a66d3a074b5b1d1ad8d6c11d9c3b0d86cba66b63863792366c6b46b626cd8b0738d66b0dc6c6ce706e38dc7381ad8e8d731b40d9c5b3635cc399b1b39835b03ce1e707630d96cd8d8d9b1b0d7306da66b98e11b36366c366c74366c5ad880
  decide +kernel

theorem part_llllllrlrlrrrrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llllllrlrlrrrrlrrrlll part_llllllrlrlrrrrlrrrllr

theorem part_llllllrlrlrrrrlrrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3638e6c6cd8365b8d8366c6cd1b361b36366c366c0d9b19ad3686cb99b06ad2d9a6b1b0366c6c6cd36686cd8d8d9b1b3606b533666cd1ad06cd38d6366c66b343a0f319d8c3671c9b38d1ad86b3399a26cd3366c6b0ba91b38e8d935b14396c6c6cd8d9b0d9b0d9b1b06ad36366c6cd1cc6cd8d81b363366c6d0d9736360d9b1b361b361b36366c371b0366c66cd361b2d9c686ad4cd9a6cd1ac07633b186cd36366c359b1ad8366c726cd8e46ad61accd99a239c6cd86b86ce3a3640
  decide +kernel

theorem part_llllllrlrlrrrrlrrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7b1c4f6388e66cd9b0db360d1ccd9b361b5b04369c6ccdc6c35cc1b4e3666d386b581cb66c6c36cc39b1b1b36361b8d8e6c6c0d6b6386d986b4d8d6369c6b3406b9c3a39c7387603abb1c47576321cb69c369c6ccdc68d730396d386d38d99b31ad603c9e706c0
  decide +kernel

theorem part_llllllrlrlrrrrlrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrrrlrrrlrll part_llllllrlrlrrrrlrrrlrlr
