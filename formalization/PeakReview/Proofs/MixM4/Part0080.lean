module

public import PeakReview.Proofs.MixM4.Part0079

/-! Mixed root 4, leaves 1571441 through 1591423 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllllrlrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccd6366ac36cc6da0db31ad86e0d6ccd856b669b0a6cd95a8d6cb446b65a2d6cb44d99b1b360366c36a5d29ad8d9b06b634e9d06ccd9a6b0cd99b3614eb16d988ecc66d98a6b9053a746c6cc6d8d58d9ab0d6ccd86b60d6c6b61d3a06cc74ec363663a974a6b635b06b4e9d030ec6d86c6cc72e935b1b360d6c69d3a056cd8dc68e574a6cd8d1ad3a6d80a6b4cb5936c6b61b15b8d28d996b1b63362dc6910
  decide +kernel

theorem part_lrrrlllllllrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllllrlrlrl part_lrrrlllllllrlrlrr

theorem part_lrrrlllllllrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllllllrlrll part_lrrrlllllllrlrlr

theorem part_lrrrlllllllrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrlrrrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b3366c6cd8359b1ad9b035b34d86b669b036b31b59b074e835a69b1d8ce70b66c4746b2d8d9b16cd88c6cd8d9b0d69ad16b4c8d96cd86cd2b5906b6365635acb646366c66b1b34d8d9680d9b1cc359b1ac6d8d61ad9a6c35b606db0d6c3a741b3366c6cc2cd99b3636616359b32b651acd996c88d6cb45ad9689b63658d9ab01b30
  decide +kernel

theorem part_lrrrlllllllrlrrrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b66c3665b23666b2d918d9a6c6cb66c1b34d8d9683666b1b3363586b669b0d6cd360366c6c6cdb18d9b81769c1b3636366c6ce60bc86cd2d98db19d3a16cd88f23599b3a74366c1741b2cd968cd96cd8d9858d96ca66ccd996c8c0d9b0d99b32d919acd996c89b36358d968d9b2b41d2da935b1b2d81b3636366c6cd82e366c6cc6cd8d9b058d99b3a6366c171accd9b1b360b0d96cd8d9859b3366c6cc2c6b3665b23359b32d9181b360
  decide +kernel

theorem part_lrrrlllllllrlrrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlllllllrlrrrlll part_lrrrlllllllrlrrrllr

theorem part_lrrrlllllllrlrrrlrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b2d9b0e71b15b328d969b34ad994366c6cc6b36366c1b363663596cd80d9b1b31b2d1b36366365686ccd9b1b343666cd8d9a03b31d86c6cc7363669b1b6360d9b19b68db01ba1b636c39c366c3666c6cd6c6b602f306cccd99b1b3361d98eb307663b0dc0d9b0d99a6cec760ec761cc1b3606ccd36763b074e8d82e8d99a6cec760d9b058d996cd8763b0d8ad9b146cb63a746c5b348c0d9b0
  decide +kernel

theorem part_lrrrlllllllrlrrrlrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b635b0da6d0
  decide +kernel

theorem part_lrrrlllllllrlrrrlrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7663acd0d8d98d9b1b361b1b361ad3366c6cd836669b66c06ccd36cd83666c6c3b36361b66c6b00d99b5a3b40dacd86db073a1ce8c78d8d9b1b1b1b6360db1b19adcc35b01b3b1c0eb316d670a752e9474ae94d5a86cd8d636366c6b1b0d6cd8d6c1ab66c6cc0ed0d99b66c1b3361d69b0eccd05b41d98ec362b5a6d13669b1b1b6361ad9b1ad0d6cd8d6071cb6396c3b31d982c0e9749ad16b4d26ccd8d9b0d6cd8d86b6c0b68db1b61d3a17074e8d8b5a6c366c66da36c16d8db0e9d08f21ab5358d9b0db33616d89d8ba471d2e935a2356a6c6cd8763b0e9c2b9726b440
  decide +kernel

theorem part_lrrrlllllllrlrrrlrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e9749ad16ad4d5a0d9b1b361d3a362b5a64366c6cd1ab536366c1b363663569b1b360366c6b1b36366c1b36366366c6cd81b3366c6cd0d99b3636680
  decide +kernel

theorem part_lrrrlllllllrlrrrlrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllllrlrrrlrlrrl part_lrrrlllllllrlrrrlrlrrr

theorem part_lrrrlllllllrlrrrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllllllrlrrrlrlrl part_lrrrlllllllrlrrrlrlrr

theorem part_lrrrlllllllrlrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllllrlrrrlrll part_lrrrlllllllrlrrrlrlr

theorem part_lrrrlllllllrlrrrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366366c6ce702e366c6cc6cd8d9b058d5d8ec3636686cd86b34d9d3a1ccd82c3666cd8d9a166ccd9b1b342c6ccd9a5b233659b32d910d9b1b361b36366c171b36366c35b1b360b1b3636763b0366b46b39a0cdce8366c6cd86cd6366b05d81b363674c366c6cd82ec366c6cd86cd8d9b05c3a746c6cc6b53636763b019e61b363668d9b1b360b80d9b0
  decide +kernel

theorem part_lrrrlllllllrlrrrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36358d9b636c1ce39c0cec366c6cc6cdb18d9ce06760d69b16b4d86b635b0e9e42ce9d1b146cd2d98db19d3a174e8d88e0d69a6c73362d9b11c6ccb58d9b16cd88c6cd8d9b0d69b16b2365b361b34ad640d9b1b36c6b606cd68d9b419ce706cd8d9b0d9ac6cd60b706cd8d9b0ecd86d9c0dcc6d873a0e6c74e1cd39c6c6c6d8d80d9c6e9d0366b6c35b06b635b0e9e41ace6c39a9cc19ae9d806d8cec760e71b0d66c6cd833974e8366d8db074ce706cd8d66c19b9c0f2746c6cc6b53666c6cd835b19b636c066d6c6d074e8d8d98d6a6cd8c6cec76033b4e00d9b0
  decide +kernel

theorem part_lrrrlllllllrlrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllllrlrrrlrrl part_lrrrlllllllrlrrrlrrr

theorem part_lrrrlllllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllllrlrrrlrl part_lrrrlllllllrlrrrlrr

theorem part_lrrrlllllllrlrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllllrlrrrll part_lrrrlllllllrlrrrlr

theorem part_lrrrlllllllrlrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3366c6cc3666b66836cc6d660ecc6d986e0d969b362b5946cb6366c5ac8c6cd8d9a3596c8d9b1b346cad906cd8d98d968d9b2b43666cd8d9a1b335b3600d9b0d66c6b1b63561ad66c35b33606d668d6c39d06b66c6c2b666cd8d614d66cad46b365a235b2d16b65a26b36358db1ab01b360d99b33616ccd89d2e91762db135a26b66c3656c8d66cad43666c6cd8d9b06ccd8d60b6c6b1b3586b66c6b0d6c11ad8d6c3a742ba5d26b44d9b2b51b65a26ccd8d99b05b363935b61ad820d6c5ad89cba45cba4d689b36366b0d99b3361b3360ad6c6cd874e851ad8d6c370b5d26d0d9b1d26cdb0d9b05b36366c3a74226b4d2d69b0d6cd85ad89d2e9174ba4d688d69a5ac9ad8d6c362b9726b440
  decide +kernel

theorem part_lrrrlllllllrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllllrlrrrl part_lrrrlllllllrlrrrr

theorem part_lrrrlllllllrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllllrlrrl part_lrrrlllllllrlrrr

theorem part_lrrrlllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlllllllrlrl part_lrrrlllllllrlrr

theorem part_lrrrlllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllllrll part_lrrrlllllllrlr

theorem part_lrrrlllllllrrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrrllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cd3718d66b1b1b5360ed1b386da346b4db30d69b0367173272d1ad8d9b30cd9b1b618f19e3039c70dc5a9b1d8e636c6361ab4d636c719cca72d068e719ccc6cd359b1b361a1b4e1ce33663669b34390d9b1b361ab51ad9b0d5a86b4d99b30d69b336606cd366366c6cd83669ac6ad4366ccd986cd99ac06b4d99b30d9b0d669b336618ec6c7630d674ec339c61b361ad3666cc366c1b363668d68db346b40738d876336b18d66c6b360dac6b51b35a86b666b0d6d80d66a6b36619b358dac29cce46b4d99b30cd69b336618e673034738ce718d69b1b361b1ad36359b0d0d9a39c67331b34d9b1b361a10
  decide +kernel

theorem part_lrrrlllllllrrllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd99ac35b3360d8ecc761b0d9a6cd1b46cd86d68dad06ccd635b360d99ac6b0dac6d80e71b0d6ccd86b61b1d8ec361cb936c6d839726d8db018d66c6b4d8738cb9c646ab66c3665b320e9d1a6cc6ccd8d6cd8359b1ac35ad1b5a0d6ccd61ad874e819d3a34d98d69b58ec1ad8d6c3a740c6b36366c3b1c65d2e9360d9b1b346ccb6640
  decide +kernel

theorem part_lrrrlllllllrrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_lrrrlllllllrrllrl part_lrrrlllllllrrllrr

theorem part_lrrrlllllllrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lrrrlllllllrrlll part_lrrrlllllllrrllr

theorem part_lrrrlllllllrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrrlrrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3366366c6cd83666b1b6683b1c2d99b31b36366c16ccd98d9b1b3426d68bb10d9b1b361ad1b66c35a1b365b235b5066cd8d9b0d68d9b1b361ad0d9b33646cd96a08d69b661ad361b16b4d99b30d69b0d89b6636366c3ac760b666cc6c6d98d86d68ec10
  decide +kernel

theorem part_lrrrlllllllrrlrrllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d999ad360d9b1b361b333650d66a6cd3661acd3666cc0d9b1b346b4d8d9b06cd8d9a366c6cd81acd99b30d66ccd980d969b3636c6d86c1b361b3364d9b1b360d9b06cd8d9b0d5a8d69ab506b4d6c6b61b1b5a36d0c366c6cd86c365a6cd8db1b61b06cd8366c6cd86ad46cd8d9b0d5a80da6d1b360
  decide +kernel

theorem part_lrrrlllllllrrlrrllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e5c9b1ae4d8366c6cd86b4d8d69b03666cc6cd8d9a1b3358d9a6cd0366c6cd86b4d8d9b06cd8d9b0d69b1b3606b34d9a6cd0d5a6cd3660365a73639b0e70d6b3661b36cc1b06cd8d9b0d6a1ce3364d9ce1b36366c360d9b1b361b41b36366c36666b4d8366c6cd86b3356075a336b4635a3ac5d626b43569b1acd361d3a1b361ab4d9a6cd0d5a6c3a74366c0ec6d866c762ec4d686b4d8da6c39c3359b1acd873860d9b1b361ad3635a6c1b36366c366c6cd80366c6cd86cd8d6c0
  decide +kernel

theorem part_lrrrlllllllrrlrrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllllllrrlrrllrl part_lrrrlllllllrrlrrllrr

theorem part_lrrrlllllllrrlrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllllllrrlrrlll part_lrrrlllllllrrlrrllr

theorem part_lrrrlllllllrrlrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d6a366c6cd86b50d99b31b36366c1b3366366c6cd80d9b1b361acd8d69b06cd8d9b0d65ad3606ccd6366c6cd0d66a6cd36680d6cd86d8e1b366b0e61e393c61b366738c35a6cd86c35a6cce71a1b366c360d9b1b361b2d961b36366c356a80d9b1b361b4d9b03c726d8c6ccd98d9b1b343666b1b06cd8d9b0d96ac366c6cd86cb54359a6cd3661ab4d99b301b36c39366d18e672366b3661b361b4d66cc36707639c3b181ad8d6c36d0366b351ad5a19b5a36b431b34d9a3636cc6c36b47583666cc6c6ccd98d875a3b01ab6635a86d68db4336b1d8635a763b06d98d8d9b0ec70369c0
  decide +kernel

theorem part_lrrrlllllllrrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllllrrlrrll part_lrrrlllllllrrlrrlr

theorem part_lrrrlllllllrrlrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccd9b1b342d99b36366135b33616d66c235acd85b6629e62e90d9b1b361ad36366c1b36366c3596c86ccd6366c6cd83666c6cd8d9b016cd8d98d9b1b360d9a6b1ad0d99b3636686ccd9b1b30235b34d616b6c27662ec47662e94e5a1b363668d968d9b1b346ad43566ccd986b3666cc0b666c6b1acd8d586b666b0d6ccd810ec5d26c6b4d86cd99ac2d9ab5135a35b336616b59ac26b41ad36359b0dad16d89b1d68bac4d80
  decide +kernel

theorem part_lrrrlllllllrrlrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b346b66c0d9b33586cd66b02d9a6b1b36366c16ccd8d9b1b3609acd99b30b59b336610d9b1b361b2d991ad9b0d96b21b3366366c6cd0d99ac6cd36681c6cd8d9b0d999ad360d9b1b361b32d990d99b31b36366c1b33663669b340c3669b31ad9b06ccd6361b5a36b05acd8d9b1b343666d9a0dad1d609ad9b0d6a35a6b50d69b33661ad36cc0cd9b1b361ab51ad9b0d5a86b4d99b30d69b33660439726c762e4d86cd66a2d6b44d6366b3585b35689ac1ad3635a6c36c76196d8b6c4d80
  decide +kernel

theorem part_lrrrlllllllrrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllllrrlrrrl part_lrrrlllllllrrlrrrr

theorem part_lrrrlllllllrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlllllllrrlrrl part_lrrrlllllllrrlrrr

theorem part_lrrrlllllllrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllllrrlrl part_lrrrlllllllrrlrr

theorem part_lrrrlllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllllrrll part_lrrrlllllllrrlr

theorem part_lrrrlllllllrrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrrrlrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce36366366c6cd838d9b1b346cd8d9b058d5b370d8e7186cd86b3366c73a360d9b03599b3639c6866b34d9b1b360c76668d9b0d6ccd870366c6cd86cd8d9b059b36366c36c6cd82c6cd8d9ce0d9b1b360b366c6cd86cd8d9b0586cd8d9b0d9ad1b35a0bc366c6cd86cd6366b058db1b61ce1ce31b36366c1b1b39c3a746c366c6cd82c0d9b0d9b1b361b36366c166b6366c39ad829acd366c6cd0cd66c6cd8d9a146ccd8d9b1b360ad99b1b36366c14db3361d1ad99b0c1ad8d9b0e6d0ae6d1b14d9b1b361b366c15acd9b0dac28d9b1b361ad8d9b059ad8d9b0e6d829b36366c366c6cd82cd9b1b361b36366c1418
  decide +kernel

theorem part_lrrrlllllllrrrlrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b6366c39b42b9b46e14d9b1b361b36366c166cd8d9b0da6b60b0d9b1b361b6366c166b6366c366d829b363668d9b1b360b366c6cd86cd8d9b058371c5b29b36c370b9b1b11b7186d35b0db0b39b1b14d9b1b361ad8d9b059b36366c366d82c0e4d9b169b635b0d8b6d1b11b5b0d8b958d9b1b361b36366c16b6366c3621acd9b172365d1b4d8b964170
  decide +kernel

theorem part_lrrrlllllllrrrlrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllllrrrlrlll part_lrrrlllllllrrrlrllr

theorem part_lrrrlllllllrrrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b32b5366d86e15b8e28e6c6c56cca6cd8d9b0d9ad82cda6b61b850d5cad1c72b4dc716cc8dcc0cd66ce2d1acdb46c5b3621b56359b38b4163669b361ad6856cd9b0db0a6b6366b0e6366c6d861b3636738366c6cd82cd9b1b361ad366c14d69b33661b361b358d99b34306d8e2b9536c715ca8d9b1b361b366856cd9b0db0a6cd8d9b0d9b342b66cd86d850726d8e2b9536c715ca8d6c6cd8736c15cda370a6b366366cd0cd9b31b614355a6ab46d8e2b9536b1c56d32830
  decide +kernel

theorem part_lrrrlllllllrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllllrrrlrll part_lrrrlllllllrrrlrlr

theorem part_lrrrlllllllrrrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad9b0d9b0e66b3614d9b1b31b2b51acd95a835b2d16b365a26ccd6cc3669ac0d9a6b1b36366c166b63668da6b60a6ccd9b1b3433669b36366c146cd366c6cd82cd66c6cd8d9b0536ccd86cd86b666c28366c399b361a7336c29d6336cc46d98cd6cc535d21b4db0e6d0b665359b1ad8d9b066d358da6d82366c6b1ad8d9b06736370a6b666c33666b4d61053666cd3586ccdb30763b076636cc361b6668d6c35b33618d9a6b1b36366c1b34d6356a0d9b1b31b2b46cd95a86ccd9a6cc3666cd36601b361b336366c3ac7660db1ad86c35b33619ad99b0c74ce91d8cecc53666c6cd80d9c0
  decide +kernel

theorem part_lrrrlllllllrrrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36369ad0ad9b1b8535b361b361b359b0e60d9acd866ce366b0a766366c35b361b039b46e15b8e29b363668da6cd82b69ad8736146b6366c366d82b9b61b85359b1b36366c19b34d636c6cd8283670dc6c5a9ce39b0b71b11b3639b0cd9c535b3619b39b086ce2ce71b85b388dc6c5a9b4d68da6d82e6c6e1058d9b1b361b2d91ad365b21b336366c6cd83666c6b66c06cd358d5b360d9a6b1ab50d6ccd86cd99b01b34d99b30d9b0d66c6ccd9a18ec6ce1b68e60d6cd8d986cd86cd366c6cd0d9b06cd8d9b0d65ac8d6cd86b2d901b361b98cd73863666c6b1b3583a67589b3666b0d9b0359b1b35a15cd8dc29b63639b461b34d9b1b343366c6d35a14eb466b66c303660
  decide +kernel

theorem part_lrrrlllllllrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllllrrrlrrl part_lrrrlllllllrrrlrrr

theorem part_lrrrlllllllrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllllrrrlrl part_lrrrlllllllrrrlrr

theorem part_lrrrlllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllllllrrrll part_lrrrlllllllrrrlr

theorem part_lrrrlllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrrrrrllll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b334d9b68db06d8db0e9d80d9b0e71b1b31b3636763b01b360d5d8db0d8e9d186b635a36cd81acdb1b61b1d3a360d9b1b0356b635b0e9d0e9d1b06d8d86ccd3674e874e8d8366c1b36366c3a746c66b5368366c6cd874e8d8cd9940d9b1b3986cd8e59b05bc1b36366c366c6cd82d86d8db0d8dad1b6c1b0d9b1b366c6cd80d9c6367386cd8d9b0e706cd8d9b06c1b365b9c1ccd8399b1b361d98ecc0d674e1b353c70335d3a0d9b1b36c6d81b35a3673419e703ac759a1b1b31ce35b5a1acd836669b1b336361d69b0eccd406ce70768db0dc3a746399b1ccd6d86b603700d9b0
  decide +kernel

theorem part_lrrrlllllllrrrrrlllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b635b0db1ad0
  decide +kernel

theorem part_lrrrlllllllrrrrrlllrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad9b1ac366d683b31d983b31d9b06c3b1b1b36366c36366c6cd86c1b36366c3636cd86c366c6c6cd8d9b06cd8d98db3600e747361b6c39b60399b1ce361b71b0d6b4d81ad9b0d6d83a7506cd8f38743a6c6cd8d6c3636cd86c06ce374e80eb1d99866cc6cd8d9b0d8d9b1b361b0d6cd8d686b366c6cc0d99a6cd8d9b06ccd36cd81d69b0eccd901b36366c39ad1b5b01d99a3b33583639d18f31d1b3636cd836669b06cd8d98d8d9b1b31b0d6b635a1ad9a6cc0399e3b00
  decide +kernel

theorem part_lrrrlllllllrrrrrlllrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73366d6c1ad360d99b1b36361b5a6c35b336603669cc6d8d8f31d03719b70399b1ccd99b66c1b33606b4d8d9a9d381cb703a7619cec31b36d1b60d99b31b1b3366361b66c36cd601b4b670e5d381b68db0d8eb46d9a1b0d9cd8e6c1ccdb61b36035a6b40
  decide +kernel

theorem part_lrrrlllllllrrrrrlllrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllllrrrrrlllrrll part_lrrrlllllllrrrrrlllrrlr

theorem part_lrrrlllllllrrrrrlllrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccd366c73361b66c36cd81b670d6e0e9d80d9b1b361cd839c6c6cc6cd6d86cd8366c6cd8766c3ce01b66c360e97589ad1ad361ad66cc359b660e70d9b0db3636619ad9b1ac276633ac41d2e935a35a6c366d61b361ce1b361b666c35b60dc3680e974a6b51ab53687336c399b0ecc759a0d9b0dacd86db074e85872e9368b56a6c366c73361d98ecc19b636c39c286cd8d9b0ecc5d989ae91d2e94da8366c6cd87662ecc4d7235a9b500
  decide +kernel

theorem part_lrrrlllllllrrrrrlllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlllllllrrrrrlllrrl part_lrrrlllllllrrrrrlllrrr

theorem part_lrrrlllllllrrrrrlllr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllllllrrrrrlllrl part_lrrrlllllllrrrrrlllrr

theorem part_lrrrlllllllrrrrrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllllllrrrrrllll part_lrrrlllllllrrrrrlllr

theorem part_lrrrlllllllrrrrrllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82cd9b1b361b4d6c1636738738d86cd8d9b071b3636738366c6cd82c367386cd86cd8d9b05c6cd8d9b0d9b1b360b1b36366366d8db06d8db0e9d80d8e71b1b31b3636763b017036c6cd8736859b36c370b1b358d9b0d9ac6cd60b8d9b1b361b6366c161b36366c36c6cd82cd9b1b361b36c16366c6cd86cd6366b05b61b36366c366c6cd82e03670
  decide +kernel

theorem part_lrrrlllllllrrrrrllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce70e71b0d9b1b360b8d9b1b39c1b36366c16371b1b31b35b61ad836c6d87636c06d361ce36366c366c6cdb1b60358366c6cc6cd8d9cda06b87336366c366c6cd82e1b334db1ad8758dcc1b636c3a76036738366c6cc6cdb46d836c6d8763b01b360366c6cd86cd8d9b05c6cd8d9b0db1ad82c6b398d9cc3672e46ce5c82d9ce8366d1b361b35a3672d05b606cd8d9b0d9ac6cd60b70d9b1b361b36366c170d9b3636371b06cd6738e707336072cd9a35a9cd81a6e3a7606cd8d9b34d8dc6c0d9cb91b35a0cd9ce00d9b0
  decide +kernel

theorem part_lrrrlllllllrrrrrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlllllllrrrrrllrl part_lrrrlllllllrrrrrllrr

theorem part_lrrrlllllllrrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllllllrrrrrlll part_lrrrlllllllrrrrrllr
