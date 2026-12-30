module

public import PeakReview.Proofs.MixM4.Part0006

/-! Mixed root 4, leaves 137464 through 156596 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrrrllllrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7639b0e70f1e1d3a0d69ad1a6cd8c6d1b63b0ec706b5a8d35b18d8db4761d8e035acd61ae5a6b06b59b0d6b4d603669cc738d86cb4d8d9b0d9c5a9b1d33606d68dad0db1b680d5ce36399a1acd8d69b0d9a6b3606ab66c6cd0d66cc6ad980db1b1b1d3a31d99a366760eb46760f1e0ea6ec1d4ba1db0d81ae5a6b435ad35a0d6ad35a1ad5a732d01cd363998ec5b89b1d3361d2e39639a0dab46d686da36d4079c69d3a30d69b1ad361acd8d69b036cd3661acd68d66b00
  decide +kernel

theorem part_lllllrrrlrrrrllllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrllllrrlrl part_lllllrrrlrrrrllllrrlrr

theorem part_lllllrrrlrrrrllllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrllllrrll part_lllllrrrlrrrrllllrrlr

theorem part_lllllrrrlrrrrllllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad4b9c59d9b0f383a743cd986e70639c69d86b3872e3586ada8da70db4d60d74731b9a0ed86e01d98e71366c6c7b0ec3706b3636730e719ac6c6d8e3b1c01f1c6763b08f38ce660754ead0b8f29b2d935b236b341d968d69ad1d681db60ed81d99a730ea6b4da3a703a9da03b47619ce89d4ed0b66d1d86cd8e86ccd839ad368ec1d4d9b1d07b0f00f15d69340
  decide +kernel

theorem part_lllllrrrlrrrrllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrllllrrl part_lllllrrrlrrrrllllrrr

theorem part_lllllrrrlrrrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrllllrl part_lllllrrrlrrrrllllrr

theorem part_lllllrrrlrrrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrlllll part_lllllrrrlrrrrllllr

theorem part_lllllrrrlrrrrlllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7568da6c743ad1ccc398eb46d363a1d63998730e6cc6cd6a1ce35a1d5a3b06b4da39b0d9c78399986ccd935a9d43666a6ce83a70d6a6b46cd86d363b06cd8cd03b1d16cd3474d8e9a361b38cd6393596a369ad1b38c69b38cbc640
  decide +kernel

theorem part_lllllrrrlrrrrlllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d4da370da71c36a6e1b360d9c69b38d0d66b46ad661b66b06ad635a8ec1ad39c359ce0738dc36369b1b380e5c9ac6d3636706b46b58da369b4369c6ce0d66b1ad586b635a0d9c69b38e40d6c6d8cec706b36639a69e34d80
  decide +kernel

theorem part_lllllrrrlrrrrlllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad68d6cd835c6b335a0d66b1ad61b703666c9d8eb06ccd4e740d6cc6b46b636c1ab58d6a35a6d03b1c731e38d86e34cd4d9b0ed1d866ce38d636681ad8e66c3599b8d3358366b4d9a06ae66c7330d5d36606ad6363666cd1ac3719ab5a360d69ab51b35a0d59b331acd661ad4d6a0359ab46cd686d38d9c1acd66c35acc35ac6b41b4e398da71cc1b34cd9b0d9c6ce1ae346b1b33660d99b31acd8d36731b40d99acd346b661ad8d9b0d6d303996cd1ccb99a1b36358d99b1b341ab5356cc3599b34d6035ad8c6b646cd636c1ab5635a8d69b40371b1c6cd8db06cd6366c6cd839d35a0d9b36366c1b5a0734d36e1cb1cc39cd6c1b68e31e346cd6c6cd8369c70ed1cb00
  decide +kernel

theorem part_lllllrrrlrrrrlllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrlllrlrl part_lllllrrrlrrrrlllrlrr

theorem part_lllllrrrlrrrrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrlllrll part_lllllrrrlrrrrlllrlr

theorem part_lllllrrrlrrrrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b933b3635ad0ecd81cb66c6d1b5b01ad33b31d71b03ad36836b4e5a366cd81eb35a00eb0ec5db09ae91b3671c6d86ce335b036cd6c359b343b35a072d6c6d878766c01d0
  decide +kernel

theorem part_lllllrrrlrrrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrlllrl part_lllllrrrlrrrrlllrr

theorem part_lllllrrrlrrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrllll part_lllllrrrlrrrrlllr

theorem part_lllllrrrlrrrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab66c6cd0d6cd3583a9d43b276463ce34e9d186ad3568d5a6ad435b36366c0799b1b30da6c759b01cb666cc6b36683a9ad35a07999366c6cd1b5a36d03b33469d9836669ad36366c1accd66cd8035ac7274e8763a31d99b2366c760eccd61b83ac7360ea9ba1d9331d9b0e980f568eb0ceb1d847b1d8674e20
  decide +kernel

theorem part_lllllrrrlrrrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79c67388f38ce71833576923b2d91b33668d9b075a8d3a1ad99b30d9b581b34d6365b34734d83666c6acd583acd1b5a06cd359b0d69b360d69b4366b4d68359b31b58731b6c0d5ad46ce1d86b633835a6c74e8c6cd363669b06cd8db06cd9b1b3606ccd98d99b3436635acd60756a356b1b360ed1cc700ddb43b60cecb47666a186da333c58e70ea6674b1b5a36c0da719e1ccb1b33351ad635a33b0d9b170ec666b00d5db0e34d6ccd46da186cb4e719ccc0
  decide +kernel

theorem part_lllllrrrlrrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrllrl part_lllllrrrlrrrrllrr

theorem part_lllllrrrlrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrlll part_lllllrrrlrrrrllr

theorem part_lllllrrrlrrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b94b99b1ad89cce6365b51ad81d4eb41b34e64e1ccd3993969a359b239ac2765366c6cd683ab46b4d9b03ad1d68366c6b68d61b3635b1ab0753ad03674c733986cd8e674c1ae4d68d69ad06ad4e66c366cd81d63ad0dc706ccd399a36669ac3566cd83a6b00
  decide +kernel

theorem part_lllllrrrlrrrrlrllrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d38e634e71ce18d5b235ac6ccd875a366e0736639ce03a71c99aa74d668dac0e6699a6b4d8d98d6686b4d5a6c0daad1d3a1d3a1d38c35b1aec1ce1ace1b636369a1ae36398e660da6c76361cd8e7073636c1ad8da3566c359b3606e363670d9c399ad86cd80
  decide +kernel

theorem part_lllllrrrlrrrrlrllrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad368dc70e5a364d9cd873686e38e706d8ec3671a0e669a9ce39c1ab661b31ad4dad0d99a6cd8369d86ccd980d699a6cb98d63666cc6b06cb34d99a6b303671cc6c726e38e58e66c1b8d8d9b0d8d936d1d86cd8e61e336606cb4e599cccd0d99cc6c6c9b4d8d9c399a3669b86c035b26d46b5a63b21b3a3a706d636cb50db1b5680d6cd1b346b66c39b06b59a3668da686d6358d6b1ac36a69ad98e606b399a359b0e6731b3980e66c6b4d1b36366c35a6d06b4d359b0d669b1ad360d9ac6b61ad3606b34d9cc73636c3b1d80d5a9acd3661b4cd66c6b406acd9b1cc730d9a6a6b34d986cd366c366c0d9b363a71b06b35635a6b35a00
  decide +kernel

theorem part_lllllrrrlrrrrlrllrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrlrllrllll part_lllllrrrlrrrrlrllrlllr

theorem part_lllllrrrlrrrrlrllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ae70d5cc3a750ea7618d5a6b35a19accd4d69b3606e8d9a6cd81d2d6a3ad03ad86c758ec1d8ec3706b4da35a6d0cd69b1b360e9d1ce0ea75a19ad98ecd81e3c7803a716cd8d49ce2d5a4738b59396875364ea6c8ea6c9d4d9035ac761b358db074e8e9d06b536b0d9ce0e9d1b360e966b0763a3b1c399d30ec71b61ccd6874e8b63999b00f3c38e91e71b1d8ec3078cd8d39c698d669a72c356a6ce3639836669b2d1b2ce65a1b366c6b4d600
  decide +kernel

theorem part_lllllrrrlrrrrlrllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8ec38eb1d83b636c0f1bb0f41ec760366c6d361c76366c3a7306da36c366c706b4da35a6b436366c6cd86cd35b03ac761b36380f1e19d3879873a33a70f381b38d8ce66b0d6b0da6c6cd867398d872ec700eb19acc766633671b18762d93b16cc875353b26c8e9a9d4d90366c6cc6cda36c36c7606d68ec36730ec71ad836cd1d86ce61d8e366c06cd8ec761d8c399b1b31ccd68d9c03715b98e3ce1c1ccb9369c6d381b2cd998d59b330d66ac6b3581b34d98d671ace0d66cd80
  decide +kernel

theorem part_lllllrrrlrrrrlrllrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrlrllrllrl part_lllllrrrlrrrrlrllrllrr

theorem part_lllllrrrlrrrrlrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrlrllrlll part_lllllrrrlrrrrlrllrllr

theorem part_lllllrrrlrrrrlrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d8e8d8d6635359cc6cd8d86b4d9a0e569a6d4da83566b356135ab1b4753a1ce235b1b86ce1b4d272cd6350d97389accd6359ac36711ab99359a6b1ad882
  decide +kernel

theorem part_lllllrrrlrrrrlrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x75a748e9ad3b31d03a9e6835789c359a66cd8d91d399a13a751b6ad0dd607b47681d69d4e0eb4e9d03a9d681ad358d69ad0d8d9b1b334d86cd8d66b03ac6da1ce398ee0365a6b46a6cd8d366c1d36b403b363475b1ad06ae1ccd39c6c361d9a68e366987538d526b69b46ce1a366c6cd86c35b36358d69b4346cd8d9b0d83b33631b3398d87664d9980d9b1b26cd8d9b06cd34d69b06ccd35a1ad9359c369ac26cd8dc366c366c6d835a6cd1b3686cd8db0366cd1b5a1b334e9c1d63b0d67306b58d5c3a6b00dd8e26af8e1d876306b4e358d939a63964d9a69b3239c6c69ce3636473334e6686ccd9366c71b300d5cd871a6b53a89da5a336693968e5a472d8d6c3636c6d84753571b1acc6b3620
  decide +kernel

theorem part_lllllrrrlrrrrlrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrlrllrlrl part_lllllrrrlrrrrlrllrlrr

theorem part_lllllrrrlrrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrlrllrll part_lllllrrrlrrrrlrllrlr

theorem part_lllllrrrlrrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3b322aea6b335b3075cd0754e1acd569ab426bc7113ce39d0c789e71ce18f2e6219d1e673870ea4f9d1b83c1e9c9d39830ed1da1ad1b366c36cd81dcd1ad81cea3669d26cceb303d3ac06cd8cdc6c365cc35cc63671a6d8d86ccd359b03669a6b31b334733681ba374368db361d836b6383ad1d686d1b668eb07b46d80dc71ce1cb46b4c6d8d8d6e1b81b398d9a39c6e0da66d3836c6366c6ce1ad3706ce635b003ce8ad9ce8761e383a745a6b98ec3731d803b2d39875365b274e81d4f341abc6c386ae9b0ce669ac6b46b3366c1b3636836ab47581bc6680
  decide +kernel

theorem part_lllllrrrlrrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrlrllrl part_lllllrrrlrrrrlrllrr

theorem part_lllllrrrlrrrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrlrlll part_lllllrrrlrrrrlrllr

theorem part_lllllrrrlrrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d9c4f8f0e70dc6e1b80cf324f38d3661b36366c365b346cb6681b66c6cc3669b361ad4d6cc06cb53a6c3569ce075366c6c6b48ecb646d8d9b0d6cc6b640d5a9ad9a0738d8e6364d99a6366c6c6a39c6c738d86cd8ec6c1ad93686cd3668d9ad03659a9a751ad35a33ad03b1b1b1cc9b2d346cd34d91ab33a036cbb34365ce360ead61b2ecc0d87d8786c73c30f8e398e71c0c6ad99b30d9b31b36835a6b51b387583d870eccd91b33668d6a6b50756c8d9b0eb41acdb2366c0d9a73361b3399a1ad3a1acd636c1acd98d6b0d9c369b06b4da2ead0d9741ccd8d9b0e71b1ce360d5b26b43666b1ad3660d99b346ccd986d3686b4d9b035a6b467561b8ba00
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ccb94da39c9b1e3670e720d99ce361ad1cc73b0dc398732d9c46d8dcc6c3c6ce0dccd1ad63707636700d66c6ad3a666a1ae4cd366731ac736336c70d680d9c6b46e5368f267306cd8d9b20d66c6b36686e38ce6635728e731b1e3670da06b366b0d69b1ab4e719a06b68d66cd60d9ada0366c7987386e6361b68ecd0d6c743b34741d8e398d9b1a730db1b7074e1ad38d606b4d8e5a6b0d9b1b2d073398d9a39c731b360d9a6b46e38e6399a0d9a6b361ad366c035a6ce61b36399b381acd68d59a72b8d60e5ad63a06e35a6cd8369acd61b906cd3663666ce1b363670359a6b46b3636686b635b0d66c6cd80d9b36366c1b36359b0d6b4da00
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1acd6c366c6b3668371acd9b0366cd86d836c6b4d9b06cdb41b63835a6b473398e69cc1b3635a72b41b366c36c1b36366c6b435a6b35836b47039cd68735b0e878e46d8d6c6cd8366c6b3586e7036da1cd6c380
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrlrlrrllll part_lllllrrrlrrrrlrlrrlllr

theorem part_lllllrrrlrrrrlrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7399b60eb1cbc0ed876c0eccd93a741d376076d0dcc0d66cc6e1adb4706d4e2da1d9b43b3a0db51d81b334e6cd835a746b358d69b3603666c9ab661b386b3636c0ecc6db36075a37600db3871d31b363391ad6b1ad838db361c399b869cc1cb4d9c5a36d3871e4c6cd8ce60366c6ce1cd8d8d9b078ced1c3666cc36d35a1cb878d8766c370e9b00ed1ae1e33878e1d36743a9ae0f61c1ccb635635b1c6e30d5b26d4727391ad368d361d9b0e36c701cb4d68d97272d0d66b1cb4d681b363666c35b1ad873398d9b00dd169e3c39c3b61e1ce81ccd35a399cc6b43969ac733935a0d9a6b1b3363666c06cb64f1b1cc78e360d69b1ad361acd8d69b06b4d9b1b3600
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738d63c70ec6e1e38766c3c0d9b1acd1cad35636c71b8c0d66b1cb4e5a1ad359ac0d9b1b3661ce35b1ad80d69cc6cb358f1c1b3358d9b1b3606b4d66b0e6b606b6366c37380e71c738c6cd8e70dc6e1ce06b4d8e5a6b0d9b1ad35835a6b1b36366c073363998d69cc6cd3983669acd86b36686cd69b3600
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrlrlrrllrl part_lllllrrrlrrrrlrlrrllrr

theorem part_lllllrrrlrrrrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrlrlrrlll part_lllllrrrlrrrrlrlrrllr

theorem part_lllllrrrlrrrrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d99b88db33660cd5d6a3d08e99ce398f1c7383666b61acd8d9b01d99a366c738e706cda366c6b601d969b36399b036cb64d69b3601b8b4ee1e70763b076b43b6c0e7506ae35c371b0d5b31b36c1bc39e00ecc7389e363c70ed361e1db0ec0d9c6ce61cccf0d5c371ae00ddb0ee0e70f1ec186af1c73876c3b837400
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrlrlrrll part_lllllrrrlrrrrlrlrrlr

theorem part_lllllrrrlrrrrlrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2cd9a6cd60e566d3720d6c4d66b5872d334d9ac7339681ada359ab66039a73469b3668db0366e1cc6cd721b4e8db306b527336366b0db1cd8793a1ce3671c0d99b2763639c6b01ad35a34d9b2d91b360399b26d4d68c7369ad839ad4741b38d9356b1b361a36c6cd8d9b06cd96cc36ce803719b8e1ad1ae49ce365cc3671b336701d8e34d98d66636738c7366606b356b09ad53ac6356a7530d91ad35b0eb31d9c0e6cd383a9b61e0e71ce139c66c9ccd1b21ad8d8d9365acd86b3561a8d9a69cd89acd8d9a359a366c40
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1bb464d5d6c3e0e9d83d1ec1b03669e1ab986e31ab4d634753352738d8d8dc6c478e358d93c71b331ce30ec71b1b2753b0d8d64399a73346cd8e6366c7300
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb666c6c8da71b366c366b03b34c769c0ea71d275a6cd81b34d9b03599b36363647669a1b5a8e6683cd8c71d66344d9b1a6cd8db06cd34d69b06cd34d5a1b358da6b82396cd8d9b06b66c6d81e638766d0ecd8366c706d36366c6cd86b360d9b1b34d9a366c0ed361d9c0db366c1d9b41b36381db18f2363b4e1e61cb0d69acd8d366c6d81d3a1d663b360d5c0739c3639c6c366b46cd86cd86b3636c0de1e1b386e6c3c35c6c1ae4dcd0d971cb8369d86b3600
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d969d239ad93ac7640ea7668365749c356c9b4ce6721cd6b6413b34ed1d981cdb681b9a373075a764e60eb4ea7503ac75a06b4d6c35a6b60e5cc369b361b86d8d83ac75a1cb6b4d835b9b00da9ab66c1accd69d06cd8d364d69ac6ce606e8d6d46b6cc00
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrlrlrrrlrlrl part_lllllrrrlrrrrlrlrrrlrlrr

theorem part_lllllrrrlrrrrlrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrlrlrrrlrll part_lllllrrrlrrrrlrlrrrlrlr

theorem part_lllllrrrlrrrrlrlrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cec2e4f87878f075a6cd83b03b8731e31b62dc47a3663d870e97621cb4d5a8e9e46c6b487638e63a71b0d99b361b3635a039c673a278f0f8783f07c1e381cce4d68f19cc72d0d69ad1d33935a0e66c73346cd8d9b1b300
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f839e0edb076c0eccd98ec7073666cc78ec06da35ce03665b61b4e2db073c3b1e06b369b4363669cd839c7369b600eda3867931db1c393c9a1ad9b1b1b360f235ad8d9b0dad81e436b4d98d9a1b38759ac6d9836701ad35a3ae4674f2341b336639b1b1cd8dc0d9b1b361b368e71b4039e1ce1d9b0f075b7039bc0edad075b01ce358f1c730d69b1b71c1b4e2d8763b3a0db47601cb4d9c5a3b68e19e4c73b0dd0e63c98366b1cb4d9c5a06cd98d9b1ccd835b1ad87336d1c399b300
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrlrlrrrlrrl part_lllllrrrlrrrrlrlrrrlrrr

theorem part_lllllrrrlrrrrlrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrlrlrrrlrl part_lllllrrrlrrrrlrlrrrlrr

theorem part_lllllrrrlrrrrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrlrlrrrll part_lllllrrrlrrrrlrlrrrlr

theorem part_lllllrrrlrrrrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1bd14cd5ce39d0e636711d93939c73878ec39d81ad8e6366c6cd806e64dd8e3b8701e3b8370e98e5acd84f320
  decide +kernel

theorem part_lllllrrrlrrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrrrlrlrrrl part_lllllrrrlrrrrlrlrrrr

theorem part_lllllrrrlrrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrlrlrrl part_lllllrrrlrrrrlrlrrr

theorem part_lllllrrrlrrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrlrlrl part_lllllrrrlrrrrlrlrr

theorem part_lllllrrrlrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrlrll part_lllllrrrlrrrrlrlr

theorem part_lllllrrrlrrrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x74ecb42bb2d91d99b2173a88
  decide +kernel

theorem part_lllllrrrlrrrrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7b19ba1b30db398d983c37544ed99b235cd9833a9d9611aec35c366c366c73839c6e16cd89b46b4da35b0d9b47606cd8b6535a35ab66c1db06cd6cd0db401ed876c1ce1d99a3b60c359c6c73361ad3636c761d8e0d667638ec700763b0ce9d13c6e1ce1e363983669d331cd8d8e69b01ce3b1d83a66c3b325da26d1b63b0d6b61d81ae936366c0d9b1b361d8ec334e99d8c3a5c99b360395b363a760e71b81b2b669b1cce600
  decide +kernel

theorem part_lllllrrrlrrrrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7a75193e58ec3390cb7b21d4b5b3635a06ad359b06e3a1ab9935666cd34d90dab6a09d3d66c0ea5d983ad86e0de46e8763b035ccd86b3a6c1ce1ab4d68d5a9ad0d9a6cd1ccd686b4d9ac0d9a6cd86d9a3ac0764ecd838d366c5a9b3396c1ab35366b6006e8af1c4e9d866c9e3c39c3c6c74ec01d38dd434ea5d1f04f320
  decide +kernel

theorem part_lllllrrrlrrrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrlrrlrl part_lllllrrrlrrrrlrrlrr

theorem part_lllllrrrlrrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrlrrll part_lllllrrrlrrrrlrrlr

theorem part_lllllrrrlrrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d6cd3661ab669b30679d19b23b336430dad3669b30d69cd9834db33661ad99b3060
  decide +kernel
