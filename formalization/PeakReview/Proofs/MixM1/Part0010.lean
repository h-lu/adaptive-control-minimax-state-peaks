module

public import PeakReview.Proofs.MixM1.Part0009

/-! Mixed root 1, leaves 195793 through 215428 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlllllrlrlrrlrlrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e4e9d1ccd39c730ec703e1d3a356b1b80db1b4758d73074f21ccdc631d3b0d9d0ec761b4371b86c83738e71cc6ce707381e70e9c7334e71b0e701da39ae0ec6d6835cc74cd6c740da9b1d4d741d3c839c74e1d8f0e9d0738e743a74700d6ba626c733393946ce951ae2db1d1b3636c1d0dae988eb61a9ad0de499b362e93a5036c9d91ab3669a8dc1d3a31d4ea34e46b4cd999ad0ce93a53951d3a366c6b1b3636687383a746ab668c3a746ab669a386e8c35b19acd86ccd9a6c1aad6a61acb65a26b2d99ac29b8e3341aad6b53156a60
  decide +kernel

theorem part_llrlllllrlrlrrlrlrlrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccd9a35a8d9b1ad86cd60e8d6ad24d5ad4c535a8ec9568d9b1b1b336686cd8d8e6c6cd81ad4cd99ad1ac1b34d8d6366c71acd43a1b335a35a366c6c6b3583a35ab491d8cd1b34cd9b1a2e93aa535b150
  decide +kernel

theorem part_llrlllllrlrlrrlrlrlrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x793a366c6e3986cd8d9b07383a746cd8d68d9b1b3439836c9d1b363668d9b1ccd839c1b64e8d56cd346c0d6c66cd8d6c1b3366c6c1b33668d6a366c6b61b3681b4cd668d99b34d835ab4c1b3638d9ad0d9b19b335a0d696cd4d0d596d33511d8f0e9d0e71c3a761c6839c6e366c366cd8361ce366cd86b66c1a1d38d9b1b361b366c1cc3a71ad8d6366cd0d06cb66c6c35b38c39b1b1b3361b8d8e6c6c0d96cd8d86e7186cd36358db1b1acd03666cd8d86cb66c6c1b335a35a8d9b1b46b3681b33568d96cd360d6ad20e71d386cd878e3a7436700
  decide +kernel

theorem part_llrlllllrlrlrrlrlrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlllllrlrlrrlrlrlrll part_llrlllllrlrlrrlrlrlrlr

theorem part_llrlllllrlrlrrlrlrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cbcd8db0d0de38dc6e1b8dc1ce039c734da1b8e70d9ce0e6c7361ce39c0e71d8ec073a3c6e0e71ce83731c6d9c36c0ec71d8ec1d8ec369d803e726e41cbcd8e6c341da70e7386e70738e70e71ce07339c0dc73a1b8e741b5b0db836d1b701ce3b1d839c763b0039c6b639c35a7381ad3974c1b8bb1c6b98e8741b66c366b8396b61b21cd5b30cdd2366c6b61acd626cd8ba41ce35a6e1b4dc0e5c9b638e6c6e0366b586cdc36cc366c6cd9b03a66d8e03b3879c1d9b0d6e0366cd366c1d6872e99d8e11b36366c366c74366c6b46ad880
  decide +kernel

theorem part_llrlllllrlrlrrlrlrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlllllrlrlrrlrlrlrl part_llrlllllrlrlrrlrlrlrr

theorem part_llrlllllrlrlrrlrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlllllrlrlrrlrlrll part_llrlllllrlrlrrlrlrlr

theorem part_llrlllllrlrlrrlrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c35acc366738d8743a5d26cd8e4d66a74c35a8d72c435a5d26d6a50e6e1cdc1b34e71ac1ccdc399ce0d9b306d33698e8e676386365b26b6361ad3666cc1d3336c6d1c86b34d69b30ea06d339a6b0e8d5b318d74b36c6c723a3a9035d2cc6b74a60
  decide +kernel

theorem part_llrlllllrlrlrrlrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cd8db0dc71b4d87336c6c0dc6d1b361b98ea369ce1b9a0366e1cdc1b339c6b06cce71ac366c6cd1b366c0e9ab669a036c72c6e365a1b668ea35a7361b999a06b535d486b339a68e8e9ab566860e66b98da1b3636c371b86d370738da6c0736370e71cc6e370371b31b8e6c1b366c36cd81accd98e66c6ac6ce6366806cdb0db60e69b86d9b306ccda73603666cda1d68e36d1d40db1ad1b8d9b06ad986ab598e669ab1b398d69a83ad403a5d272e9c2d1b1cce6335b3136b471b66c3ac1ae46d6ab08d9ae4a0
  decide +kernel

theorem part_llrlllllrlrlrrlrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlllllrlrlrrlrlrrl part_llrlllllrlrlrrlrlrrr

theorem part_llrlllllrlrlrrlrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlllllrlrlrrlrlrl part_llrlllllrlrlrrlrlrr

theorem part_llrlllllrlrlrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlllllrlrlrrlrll part_llrlllllrlrlrrlrlr

theorem part_llrlllllrlrlrrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b2d66335b136674e1b363b1c1b361b2d9a2d5a5ad34d4474b669b398751d48732e71a2cf4a1ad8db1d835a6d8db0359ac3699b1b4da361ad46b4d6365a366b46b4d90ea8365b34746cce70d6c7638356cd0d56ad3510ec71cc6d8e8e706b4752ea91b57334506ad74a9874aab696b58c574a6b552a689ada54ce966cdd0cd3a51b543a390
  decide +kernel

theorem part_llrlllllrlrlrrlrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b66c74e0dce235b19d278e39343e1b4e8d5b31ba06d9b1c1ccda6335b18e746cd874e89b340d9a9a6d33c54d4355b34566a6cd4db23a93936535ac9544
  decide +kernel

theorem part_llrlllllrlrlrrlrrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d366c4d9b36236669b363586e8366a9b35a475235b1b26cd991ad4c6ad62366d1b46ccd8d6a1d1d49ad6929ba8ad0e6c9b64738d8da68d9b873360ec706d936c8d65b34d46c1b35b136c8d669b34d46e0d9a9b647486cd8d8d9b34366c71b3366835a5b358c35699ad33584d9b1a6ccd8d6a1d1d23b1d86d1c9ba283a555b2d6a62b4e54d0
  decide +kernel

theorem part_llrlllllrlrlrrlrrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1bb1d86cd8dc6c39c0f386d3a356cc74ec03ce1dc1b8cdc68738da639c6cda0d99ccd0ed1d86ea07334e71b0d6c3a791b4db074eb0c0de38dc6e1cdc1cc1bb1d86cd371b0ec701d8f0d9c9ce439c78d8738e781b38d8e6c730763b0ec76039c731ce8d9c1ccda61e63b0db1d83b1d86b6803a7519b4763c3a8d937451acd6c561ad8e666e390f436ba6239c6ccd987389ce3a3643999b362ea4d6940
  decide +kernel

theorem part_llrlllllrlrlrrlrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlllllrlrlrrlrrrlrl part_llrlllllrlrlrrlrrrlrr

theorem part_llrlllllrlrlrrlrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlllllrlrlrrlrrrll part_llrlllllrlrlrrlrrrlr

theorem part_llrlllllrlrlrrlrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3371b436c71b63a83a7435b31756a23a7466366c73706d363734371b1ab9c06cb663a99b5a381b34dc6d0d6a35acc6ccd3669ac1e81ab698ea5d68c33a5e88359ba530e966e946c6ad98b5a936ae58a35c1d30
  decide +kernel

theorem part_llrlllllrlrlrrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlllllrlrlrrlrrrl part_llrlllllrlrlrrlrrrr

theorem part_llrlllllrlrlrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlllllrlrlrrlrrl part_llrlllllrlrlrrlrrr

theorem part_llrlllllrlrlrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlllllrlrlrrlrl part_llrlllllrlrlrrlrr

theorem part_llrlllllrlrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlllllrlrlrrll part_llrlllllrlrlrrlr

theorem part_llrlllllrlrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9cc6ce7035a6b4d9b03669b3a586ad9a1ad4c399b3760d9bb01b36366c6ceb6181b35b45a36763c2d6d10d9b1b360d9a6cd61ab6680dccd3d271b09d6a47a4e1ad3b3627474c766c4eb48eb49c13b34d9a23ab99a27a40
  decide +kernel

theorem part_llrlllllrlrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlllllrlrlrrl part_llrlllllrlrlrrr

theorem part_llrlllllrlrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlllllrlrlrl part_llrlllllrlrlrr

theorem part_llrlllllrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlllllrlrll part_llrlllllrlrlr

theorem part_llrlllllrlrr : start.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ba8cd635b1ad366c1c6ad93a8c3a66c756a4e360d666b316b626e718e367436cdb0c6f11b8e968da0d5ab0d55ab532b31359cb146cd6674acd15d287a33358d6cc72e98674b46b0d68d66cc639b636b0e9b06e6c61ce8dac356cc5ba23a5a1e4ec761ab668e9d80db368e9b03b1e61ccce661ccd39c6c3a8e9d98706ad98cf1c6c81acd534d674e8b346b541b34d99a3334ea54e954da6c6cd986c6ad9386ad98a6ad9a2cc6cb5a98ace543a1d335a8dcd8c71d2cd6835aa3aaa435a5d26ad9a2cea358d9cc733986b4752ea91b56a51d4ac3a3a935b53141acd9a9a0d5ad1b3366c1ad98d59a74cccd35435a4356a6b51d33752a627a390
  decide +kernel

theorem part_llrlllllrlr : start.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlllllrlrl part_llrlllllrlrr

theorem part_llrlllllrl : start.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlllllrll part_llrlllllrlr

theorem part_llrlllllrr : start.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b363a4dad235b19ad30d9b1ad26cdad886cd8cda0
  decide +kernel

theorem part_llrlllllr : start.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlllllrl part_llrlllllrr

theorem part_llrlllll : start.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l (by decide +kernel) part_llrllllll part_llrlllllr

theorem part_llrllllrl : start.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7c5b6c3c0f435cc5b3670c6cd359b0b66c51d2e98d6cc5ad8a1b6368d9b1ad82d9b1b3618d99b31b336616cd8a399b63685b33670c6b363666cc2d9b140db6e91d21ce2e9738a3678b5b1439c5ad8b9c51b3a366c5b3628366c5669ad8acd1cce70acd366c56680
  decide +kernel

theorem part_llrllllrrll : start.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3363669ac2d66b44d69cb466b628d99b345d26b35a2d0da6c6cc72d6c4d8d9b05ab4d5a26cb9365b23366c51b363666c2d66b44d69cb466b4a0
  decide +kernel

theorem part_llrllllrrlrlllll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad8b36366c5a74b0d9ad1666aa6cd399b0b5b134d6b15a60
  decide +kernel

theorem part_llrllllrrlrllllrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6c6b7035b3479e83b06ad37269ac839d48d6c6b986b58eb5078ce4d3568e71e1b89a9ad8acd43a91e34ea435ae70d7381ec3da0f1c3a798763b036e269d2b4c7394d366c5a6b58a681ba74395a61b3c70e771b0f03669acd872d6396da4d03763a70733a9c1b8d1b8dc3a35ac4e94f4668766d8723acd9a360f63470e6c6d86ae6686cd36b0ea1d9b50c6ccda3a3a4d06ab3a6ad685a66a8daa0db1ae61ad89ab365d2a8c0
  decide +kernel

theorem part_llrllllrrlrllllrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cbb0d8d9b874730ee3706e1b3639730f8703666b62d3836b4e5a1d6c0e9699cb98b9387475ac30f33a1bdc0738e71e383a6707a783e0e5b3b0d9b60738bd6c01cce62e635a5c8e71ce19cc6ce62e41b65b49ccdb2983acd681ce370d730e9c35cc5c8d71b61ce3b1c1d371b838738ec70f23983674b4c36b4da66875b00
  decide +kernel

theorem part_llrllllrrlrllllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrllllrrlrllllrl part_llrllllrrlrllllrr

theorem part_llrllllrrlrllll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_llrllllrrlrlllll part_llrllllrrlrllllr

theorem part_llrllllrrlrlllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4e71d38738ecd689c0
  decide +kernel

theorem part_llrllllrrlrlll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrllllrrlrllll part_llrllllrrlrlllr

theorem part_llrllllrrlrllrllll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd6c5d26c35b1699b33d1675a51b0e8eb5135a50ce97336988e6731cce619b8e36371c78c2e711b370b56cd16874b5d313636a6d61726a1ce39c39c73838dc6e1b8e1b6370d71e06b5873235c6b619ccd8e6730b64359ac5b98e8d6d931d826d74c4763b0b9c4d74506b51aae669a8b4cd5353a59ad4b1cc793346b62ce669cce61639ad62c36752c6c166ab55b334599a6a2c6ad668b31ab5ca98ace5426ccd4d9d4a69b342ea90
  decide +kernel

theorem part_llrllllrrlrllrlllrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6e99b4d68368db361ce371e0e71b8dc0d878d731ae610db369b606f0771ad839c6d8dc1ce371b41ad63740ee1b398e66cc30359a6b4d436ce1d8f06ad686d5369c274e4b46b7136399a39cb86d91cb35b31639a0ce559b8b9353544d66b351721b63c39d870d69ad0eac71d8a4e5a58ec766c1b46cb39a6d858e6b58a1dc3acd6c0dc39c761b38e1ce3366c41ab58e1ae33658d5b459a9a3acd6866c6d3a339c4d6d1720c6ccd63666b930b56ad1070d99b713473374e89a16ad4d74a88
  decide +kernel

theorem part_llrllllrrlrllrlllrrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3662db398b5a4c6d46e9c6ce85b3589ca36b62e9304
  decide +kernel

theorem part_llrllllrrlrllrlllrrrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d35b0
  decide +kernel

theorem part_llrllllrrlrllrlllrrrrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e370ce8e95b39b435a366c43ad85e91d9b31748371b8761d1b362b9ad86db06cd86cdc21b67833b36236e36371ce0e8d9b3440e6730d6c6b94d359ce29ab50635751c75b0bd23ad98b435707475ac23c7879c1b1b362bb8786d36873886b63c70f43b36235b15b36370d9b1b60d9ac369b1ad39c1072f3839c636715cb66c3990d9b1cc766c1d2f1e11b362b9b1ad1b361acd61b370d9b081b38d9b06cd8d6738a762d3b146cd3ce169d8a0c799ce0ceb62373a3639e1d383a356cc43ad1675ac50d69ce37071d9cc46b62b9b1ce86b639b606cd8738d8e71cc21d9cc2eb623738ce9d1cc3a35ac40d9cc35b1ab534f459a9ab5060
  decide +kernel

theorem part_llrllllrrlrllrlllrrrrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c2e673135ac5ad88dc6c6cd86b61d38d9d0c72cd39c5a74b0b67310
  decide +kernel

theorem part_llrllllrrlrllrlllrrrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrllllrrlrllrlllrrrrl part_llrllllrrlrllrlllrrrrr

theorem part_llrllllrrlrllrlllrrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrllllrrlrllrlllrrrl part_llrllllrrlrllrlllrrrr

theorem part_llrllllrrlrllrlllrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrllllrrlrllrlllrrl part_llrllllrrlrllrlllrrr

theorem part_llrllllrrlrllrlllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrllllrrlrllrlllrl part_llrllllrrlrllrlllrr

theorem part_llrllllrrlrllrlll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llrllllrrlrllrllll part_llrllllrrlrllrlllr

theorem part_llrllllrrlrllrllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74b3359b316b6274b0d9b3169d29cb3ca363b85d1b66c5c86b3d2835a3a6b561366cc5a0cd6974cdd2a742378db06c76359b3984dc86e9c6d35a0da37387339c39c6d8e0c6d69ae6106ad5874da2e4e53a9536cc6d98751ce89ce8b1ab4da69b30ba4e9426ccd63666cc2ea43a7466e91cda2e94d3535b1b39866ae668b91b8ba51b4ce950b5d2aa4d5acc50
  decide +kernel

theorem part_llrllllrrlrllrll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llrllllrrlrllrlll part_llrllllrrlrllrllr

theorem part_llrllllrrlrllrlrlllll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d68ecd98cdb11d5b487596d2383d69ad07ad35a06eb4d683d6b00e71b346ce66c1ab561ab66a26ad9a2c6ab669a2e4cd47371cc3b360e669ad1cd8d399a836cd1b6686b558366b1b6686d61ada235a6c72c6b4d68d9c721d51ac6ab5668b1aad668b4c0
  decide +kernel

theorem part_llrllllrrlrllrlrllllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x76e1b703c716cd371b0d9b346d9b00ee363c73073636c35acc35b34d3669ac03c786cce71b06cd3c6d0db1d835a6b33669a06d8db0d5b30d6e316cd4d9b30ea03e3c1b787386e3706d8ec079ce1b70371e1ccd639c6b0766cd1cd9b0072e71cc6e39c0e6e1cdc1ce1b339c6c39c6c6cc6ce70e66c03c78733639c73073358d9ce0d6b30db346d86b34d9a6a00d99ccd61d1d359ad33431ad98bd4874b931ce358f1c73a0d5b30d666b358733635a639c731b34d681d6b039c69e38e70746b4b567334d44359acc5d356acd0c6b52e80
  decide +kernel

theorem part_llrllllrrlrllrlrllll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrllllrrlrllrlrlllll part_llrllllrrlrllrlrllllr

theorem part_llrllllrrlrllrlrlllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6f70f81e740f987e63700de70ee0d6c6d3b01b9e4781b33668e8d6c4f358763b0ea1b7107c3c3c6cd63b1d80db98f30ee80e71b1b8e706b61b34e66c35a1d66b60ec761ab3666a0f1d3b080
  decide +kernel

theorem part_llrllllrrlrllrlrlll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llrllllrrlrllrlrllll part_llrllllrrlrllrlrlllr

theorem part_llrllllrrlrllrlrllrlll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x76370e71cc6ccda61ce39c3c5e89ad03b1b1b34d4e66c6b340ec7386cd364e66c6b341d8d8daa0da6d1cf0d8c6ce70dd873c186b4d4d3669ad1ab0dd06b4d6356366c73348ea46b4d8d6639c731b34c3aa9355acd10d74f383cc79c0ec5d6c278bd10dd1bcc1af384e9766c206bcc747631e8b4d61b3a63ce1789e2d01b33ce1d86c6b4d61d3cc3c7835e89ad0366cd353a66c6b3406cd8d9ba1366c6cd88d9b1b346b4d46cd8d9b0d9b1b341d8f0366c6cd89b4d9b11ab33669a9aa37036731bc3631b36366e186ad34d9a9a9ab0dd06cd354d9b1b348ea40
  decide +kernel

theorem part_llrllllrrlrllrlrllrllrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7370f0dad6c1b61b64da1bb360dbb036cd686d80e6e1cdc1e3e06cd8e71ce0d9e3b01e4cd369b46c3761bd06cd946b4d686ec36d60dd686add0366c6cd00e7878dc1cf0f1e06d3d0e98db1b86d381b8da3698dc6d86cda0e71ce1ce3661ce39c39c7380d5b31d2e4e5354d97a86cb1d2d1d8b4d4037a1b86f0dc1ccd39b46c1b8d8dc6c39c7361b8da1ce39c371ce035a6accd69a9b01b6368da6371b61b368356cd0d99ccd1b34d68d58d9b1b346cd3507a80
  decide +kernel

theorem part_llrllllrrlrllrlrllrllrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b8e7c0f1cf6036b271b1b9c4da37260e6d1b1cdc39b41ce39c39c730d9b8738e701ad98d69a9a6cd35a35a603c786cda1e3c3c6d06cce99b06ccda746c39c731ad351ce39c3669ad03a6ad5980e6c6c7363706b646b6635a6a6b1b363668da6a0f506cd369d1b0e8e9ab5a6a6860
  decide +kernel

theorem part_llrllllrrlrllrlrllrllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrllllrrlrllrlrllrllrl part_llrllllrrlrllrlrllrllrr

theorem part_llrllllrrlrllrlrllrll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrllllrrlrllrlrllrlll part_llrllllrrlrllrlrllrllr

theorem part_llrllllrrlrllrlrllrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1bcdc3c390f8e1ce39e1e386e39e0763c037878739b0e6ce0dcd1ce6c07335cc6e4366c6cd86e63b0d9b86e601d9b89b643b35b136c83b39b18d9b886b66cd26cda403d4793cde0de0e6072e6e687383b4e1cd8e70d9b1b361cd8d9b00f4e1e9c1e6c9b643b64db200
  decide +kernel

theorem part_llrllllrrlrllrlrllrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrllllrrlrllrlrllrll part_llrllllrrlrllrlrllrlr

theorem part_llrllllrrlrllrlrllrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6f438fc786cd873c396c078e39c738dcc39c6ce70079cc6e7039c6e31b8d986d38d8f1b46d30db346d9b00f3339c68738e639c73835733435ad366a01ee35cc39ae40f2f1c6cdc1e38d9b00ee70f381ce4db43c6d86d36878db0db1b41b66c3b40771b1e360e71cf06e39e074e36369e1d30766d346cd9b000
  decide +kernel

theorem part_llrllllrrlrllrlrllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrllllrrlrllrlrllrl part_llrllllrrlrllrlrllrr

theorem part_llrllllrrlrllrlrll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrllllrrlrllrlrlll part_llrllllrrlrllrlrllr

theorem part_llrllllrrlrllrlrlrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1f88f71e11cb96cd3c6c3b1c037d383db1bc1c80d9eba35cc0f1e701af5cc35d81cbcf0072dc6cd878d9b0399ce1ad8db0e66a73399a03b1c6d8da86b61ae6639d1b6035ac6c73670dac1ad86b63974e0c6e70f8e0d9cc6e98399c6ce3686ad560d69b986ada1b520e79a1ed06ce70d738356a6ad46cd9a35cd01d8da366d0d9b0d74e8738ce60739b0d9ae0dcd87371b0399b538359b31b63a8dcc6d681d683ce1d86e9d0f381ae38d5cc371b1ad3983c5a6a6ad1ad353a745a6c0798f30db1e60d66b86d800
  decide +kernel

theorem part_llrllllrrlrllrlrlrrlll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ef90787c8f388f67071bad83ae700ef3074e7a00f85cf1e0fce0e0fa1b874bad13b38d9b0766e01e3635a79c7383ae400f398e1bb360dcd9b06cbb366036a6eb436b1e80dd9c1b5c8dad39b1b601bad0dd86d3ae600e7a1ec4ed8c1b3a7a41d730f33983738da6d826d6c74439c75cc4f38da708079d239cf1d03cd1b9d3036c9b1b37487338ee2397436671ad2e91b5b0e3e880d69d9ce0f0d9c6b83ae707c1ce36703b38db0791d338e561e71ce0ee2374ea1c6cc00
  decide +kernel

theorem part_llrllllrrlrllrlrlrrllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e2df383c1e7ce01d718e6e836770c79c7383b8dc03c766c61f43a63cce7079c73c00379a1de06cf1b0d9cf03a6726b46ce4eb1721b363b1b0d9dc6d83a00f34739b0768dcd81b363b1c6d90e5c791cba1abce835a5b0e71dc4074eb9c1e6c1ce35c1e8f983e19cc1e71b0f23666b0f339879c6c1e74336601b6378396c6e386b98d9b80d6d31d333e2747483c678c78e359c3cdc1c6b8d60d69aa7a4cd96600
  decide +kernel

theorem part_llrllllrrlrllrlrlrrll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrllllrrlrllrlrlrrlll part_llrllllrrlrllrlrlrrllr

theorem part_llrllllrrlrllrlrlrrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7c63dc7383ce701e5ccd9c399cd803f6383f01af9a6e0ee36c00
  decide +kernel

theorem part_llrllllrrlrllrlrlrrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrllllrrlrllrlrlrrll part_llrllllrrlrllrlrlrrlr

theorem part_llrllllrrlrllrlrlrrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cfc7038
  decide +kernel

theorem part_llrllllrrlrllrlrlrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_llrllllrrlrllrlrlrrl part_llrllllrrlrllrlrlrrr

theorem part_llrllllrrlrllrlrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrllllrrlrllrlrlrl part_llrllllrrlrllrlrlrr

theorem part_llrllllrrlrllrlrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrllllrrlrllrlrll part_llrllllrrlrllrlrlr
