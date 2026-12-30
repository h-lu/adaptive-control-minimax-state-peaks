module

public import PeakReview.Proofs.MixM4.Part0101

/-! Mixed root 4, leaves 2002633 through 2022539 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrllllrrrrlr : start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ccd9a6c3669b3635a0db31b660db31ad9a1b8366c6cd872d9b06cd8d9b0e5ca1b36366366c6cd8366c6cc6cd8d9b01b36366366c6cd8366c6cd1cb66c0d99b363661b3366c6cc035ad86b4366c6cd8d9b06b3635b3606b6635acd81ad66c366ccd83a741b98e6366ce18d9b1b346cd8d9b06cd8d9a396a0d9b1b361cae46b4e57286b34d9b1b34359b1b36366806cd8366cd35856b666c29d98aec51d98aecc5395a86cd8d98d9b1b360d9b1b31b2d9b03666cd8d986ccd9b1b303359b1b36366c16b3635b3609ad66c2d6b36111ad99b0ad6b3614e95d28eb15d8a6ad43669ac6b66c1b34d635a86cd99ac366ccd605b3366c6cc3666c36cc7660a0
  decide +kernel

theorem part_lrrrllrllllrrrrl : start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrllrllllrrrrll part_lrrrllrllllrrrrlr

theorem part_lrrrllrllllrrrrr : start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d2ba5356a356a6c366ccd85b336b09d2ec45b662b6cc5395ca0e95d29ab51ab5361b3666c2d99b13a5d88b6cc5b626b44366c6cd872b53568d5a9b06cd8d9b0d5a9b1ad360366c6cd874ae94d5a8d5a9b06cd8d9b0e5d26c5ad321b34d6366c6cd83669ac6cd8d9b00
  decide +kernel

theorem part_lrrrllrllllrrrr : start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllrllllrrrrl part_lrrrllrllllrrrrr

theorem part_lrrrllrllllrrr : start.l.r.r.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllrllllrrrl part_lrrrllrllllrrrr

theorem part_lrrrllrllllrr : start.l.r.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllrllllrrl part_lrrrllrllllrrr

theorem part_lrrrllrllllr : start.l.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_lrrrllrllllrl part_lrrrllrllllrr

theorem part_lrrrllrllll : start.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_lrrrllrlllll part_lrrrllrllllr

theorem part_lrrrllrlllr : start.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b365a359aad0d6cc6b60b66c6cd61ce84d996c9b8d2b6651acad939c695b3286ccd8d9b1b34359b2b416ad3656c8d5a6cad943666b361b3582366cb45acd9689ad8d9b05b358dac4e9d09acb636696cc8b596c9b34b6644d66cb46b355a82d66cb645ab4d65b226cd6366ac10d699ac6cd66c35ad83a62e9749a1ad3358d6c6b61a5d3a320e96d26b46b4c6cd6366ac36c6d82db16b626b41ad8d362d6a68d9ab46ad5a26d8d6c16b6393621b34d699ac3669ad33580
  decide +kernel

theorem part_lrrrllrlll : start.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lrrrllrllll part_lrrrllrlllr

theorem part_lrrrllrllrlll : start.l.r.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b335a6b1b0b666b34d84d6b25d623745a8dd16c9ad1ad35a29d32d9365a8d9b1a6b635b05b37421b2d34d697493659ac6b63b0ba744d96816b2d94d6a2396b3616b59b09d4ba474ba4d1ad35a359a35b19d8ec17633a6235a6c6cd1b3a742d9b10d99b1d8ba4d635a61acd35a69acc0b59b1b362d686ccd9a5ac1ad6668d6b3410
  decide +kernel

theorem part_lrrrllrllrllr : start.l.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad363668d69ad1b2d0d69b1b346cd8b5a6b40d9a6c6b4d68d686b3635a6b46cd02d96c9b2d69b05b4db2235a696d36c26b46b668a6b36c6d82d96c8ea5d49b36345ad35a621b4ec2dd135a3669ad14ec745cc9b2d91b3634d9b1ad82d69973a205b2d4d8d94d5a66b488d9b1b346cd8b5a6c1b2d366c5b3486b3635a6c6cd0d66c6b3636605b33669b0d9c6cb0d6cc6b6609ad8cec760ba5a9cb43a97526cd8d9b05ad35b1ad823674e85b329d2e9366c68b5a6b6310e9749ad1ad3586cd8d9b0d6c6d82d6c5a762ec41d2e935a35a6c35a763b05b39c20b59ad1b361b362d9b11b2b64d9b16cd886cd8d635a6b46cb43669b1b362d69b010
  decide +kernel

theorem part_lrrrllrllrll : start.l.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllrllrlll part_lrrrllrllrllr

theorem part_lrrrllrllrlrlll : start.l.r.r.r.l.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b34d8db360d66c6c366cd3586b669b02d99b16cd89b59b0bb310d9b1b361b32d651ab3665b286cd8d9b0d9b1b360d9b1b346cd8d9b016cd8d9b0d95a366ab50d9a6b1b36366c1b336366c6cd808d99b1b361d9c3b305ad8db0e9d09b365aa366cb50d99ac6cd8d9b06ccd8d82d9ab1b3561b3366c6cd0d99b0435acd85d689ad1d98ba4d86ccd98d9a6cd0b59ac6ccd984db17623666c6cd8d9b05accdb3426d68bb10762e93635a6c35a6ccd986cd8696cdb30b5b1397202d6c5b62762e91d2e935a1b356366b0d671b1b3360b66c6cd86b636c11d8ec362d69ad0d9b1b361ad8d6c16cd8d6c3b1d821cb4d8d69a3666c5ad89d5a8bb44762ec4ea5d20d69a6cc6d8bb13a5d23a5d26c04
  decide +kernel

theorem part_lrrrllrllrlrllr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4d8d9b0d6c6b61d3a1762e935a0d66c6cd1d8ec362e99a43666b1ad36359a1acd359a6cc0b669b1cb4d68d69b06b363665b341acd99ac35acd04
  decide +kernel

theorem part_lrrrllrllrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrllrllrlrlll part_lrrrllrllrlrllr

theorem part_lrrrllrllrlrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd36362d66c6c4d9c6cd8d9b05b3362365b16b626b4bb10d66ccad1acd995b286cd8d8d65b0d9b1b361ab416cd366b0d99a6cd8d823666c5b3626b62d6c46d8bb13b17486cd95a8d9b2b50d9b1b346b1b36358d82d9ab1b361acd8d8d99b04396cd8d9a16b669ac276668bab11d92ecc4e9686cd8d8d62d9b1b361ac4d9a6c6cd85b3366366c6cd82365a6ce3616b64d6cd08759c2ec4e968e969b0d9b1ac6c5b34d63626b34d9a6cd0b59b11b3362d9b135b176202
  decide +kernel

theorem part_lrrrllrllrlrlrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrllrlrlrlrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd3668d9b1b360b666b1b36366c1366cb645b356a2359b1b36366c16ccd9b1b3426b666cc2ecb510d9b1b361b3635a6b05b36366c366c6b3609b33663669b342d5a9b336611b36366c359b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9a6cd08359b1b34d9a16ccd9a6cd09b62ec46b669ac2d6ccd84eb17621b36366c366c6cd82d9a6cd1b36366c135a6ccd985b365b22366c6cd86cd8d9b05b363668d626ad4d99b30b5a6ccd9840
  decide +kernel

theorem part_lrrrllrllrlrlrlrrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d968d9b1b346ac3669b1b36366c1acd8d9b1b3602d9a6c6c5b3363626ccd9b1b342d99b6684356a6c6cd8763b0e62e9d1b146b2b64ec761b16cd286cd8d9b0d9b1acd8366c6cd86cd8d9b016cd8d9b0d9a56ac8d66ccad94366c6cd86cd8d9b06cd8d9b0d6cd808
  decide +kernel

theorem part_lrrrllrllrlrlrlrrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d5a9b1b360b66c6cd86b2d44d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b346cd8d9b05b363668d626cd358d9b1b360b669b1b36366c10e95d29ab51ab53561accdb360d99b0db361b5a0b5b34d61ad8758e851cad4d5a8d5a9b0d9b1ad8763b05d8ec3a6286acd8d9b0e5a6c72b94d68366c6cd86b4d8d5a9ac05ab36366c3b1d87315d2d35a2366c6cd874e8d8ad9a50d9b1b361ab53563566c1b36366c3566c6cd808
  decide +kernel

theorem part_lrrrllrllrlrlrlrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrllrllrlrlrlrrrl part_lrrrllrllrlrlrlrrrr

theorem part_lrrrllrllrlrlrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllrllrlrlrlrrl part_lrrrllrllrlrlrlrrr

theorem part_lrrrllrllrlrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrllrllrlrlrlrl part_lrrrllrllrlrlrlrr

theorem part_lrrrllrllrlrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllrllrlrlrll part_lrrrllrllrlrlrlr

theorem part_lrrrllrllrlrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7662ec4e9748e969ad0d9a6b1b16cd363626b36366c6cd82d99b11b3362d9b135b34d616d883a5d26b46b4d61ace36366c35b3361d66c0b5b16b62762ec40d69b1acc73366c6cc2d6cd3584ead17588eb385d989d2d06b34d98eb385d989d2d1d2d3602d69ac6cd1ad8b6c4ec5d88e9726b416b34d63b1749d2d1ad35a09acd3b1749ac6b4c2d99ad34d6610
  decide +kernel

theorem part_lrrrllrllrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllrllrlrlrl part_lrrrllrllrlrlrr

theorem part_lrrrllrllrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllrllrlrll part_lrrrllrllrlrlr

theorem part_lrrrllrllrlrrll : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrllrlrrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b336366c6cd0d99b1b0d6b361b359b02b66b3616ccdb09d2e91365a6cd2b651b2d36656ca1b36366c365a366c6cd86cb416cd95a366cad43666c6b66c1b3363582359b1b1b361ad98d6cd815adb0d9b0e9d0a6b4d656ca359acb644d9b1b31b2d1b6635682d9ab46d626b363636c6c10d6cd3616b6c27662ecc474ae5396a1b363668d968b66c6cd1b2d13669b1b36366c16ccd8d6cd82359b1b16b363626ccd9b1ac2d6c41b6c2dcc53a5d2356a6ad43669ac6b1b3561b3366c6cc3666d605b336366c36b31d820
  decide +kernel

theorem part_lrrrllrllrlrrlrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d98d9b1b360b66c6cc72d9b04d66c6cd8d9b05acd8d9b1b3608d66c6cd8d9b05acd8db3609ad9a6b0b5b34d84369b1b361d8ec362d69ac46cd8d9b0e71b16cd286cd8d9b0d69b1b360d9b1b361ad36366c05b36366c35a696c8d9b1b361acad90d9b1b31b36366c1b36358d9b1b36023669ac6b66c1b34d63561b3669ac35b34d605b336cc2d99b135acd85b59b086cd8d9b0d9a5aca36569b34b594366c6cd1b36366c1b363668d9b1b3602d9b1b361b2b646b3656a1b336366c6cd83666c6cd8d9b010
  decide +kernel

theorem part_lrrrllrllrlrrlrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b363668d9b1b360d9b1b361b36366c0d66c6cd8d9b06b36366c6cd80d671b3636686b36366c6cd81ad66c35b3360366c6cd86b4b5a51b2b64d696b4a1b36366c35a6b46b535a8366c6cd86cd8b5a6b501b36366c35a5ad2366c6cd86cad690d9b1b361ab536366c1b36366c35a6c6cd8039c6c366c6cd872d9b06cd8d9b0e5721acd8d9b1b360d99b1b36366c06ccd8d9b1b360d99b1ad9b035b3361ad99b01ccd9b0d9c39c6b4d868d9b1b361ad2d6946cad935a5aca0d96c9b2b651b2b64d95b286cd8d9b0d996cd8366c6cd86b2b6406c8
  decide +kernel

theorem part_lrrrllrllrlrrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrllrllrlrrlrlrl part_lrrrllrllrlrrlrlrr

theorem part_lrrrllrllrlrrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrllrllrlrrlrll part_lrrrllrllrlrrlrlr

theorem part_lrrrllrllrlrrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad66c2b5acd853b15d28e95d29ab50d9a6b1b36366c16cd358d626ccd99b0b666ccd845b33669ac2d99b584db316d9888d6cc5ad89ae45d2e935a26ccd8d8d9ac35acd86cd66c0ad99b33616cd89d8b6c44356a6ad1ad361ad99b0b5b3614ecc5d28e95d29ab506ad4d8d9b0db316d98a74b51d2b94d5a80d5a9ad1acd86b662b5b314e95d28e5729ab506b4d2d64db316b626b45ae4d886cd8d9a356a6b1b360d9b1b346ad4d8d9b00
  decide +kernel

theorem part_lrrrllrllrlrrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllrllrlrrlrl part_lrrrllrllrlrrlrr

theorem part_lrrrllrllrlrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrllrllrlrrll part_lrrrllrllrlrrlr

theorem part_lrrrllrllrlrrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrllrlrrrrlll : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3366c6cd82d99b3636684e5b363585ad9a6b08dc95e629d92e50d9b1b361b2b53616cd8d9b0d5a9b1b3609b36366c3569b0b66c6cd86cd8d9b046ccd9366c6b60b65b26ccd9b043666cd8d616ccd9b1ac26b59b0b6b3611d2ba53a5a86cd8d9b0d9b1b360b66c6cd86cb44d9b1b31b36366c16cd8d6366c6cd823669b1b36366c16cd363589b3366c6cd82d99b36366840
  decide +kernel

theorem part_lrrrllrllrlrrrrllr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366366c6cd82d9b1b31cb13669b1b36366c16cd36366c6cd823666d315b33669b0a6b64ad6ce14359b1b1b8b64b591acb66c39c6c56b4d21b36366c3656b26c366c6cd86ad4d5a366c05b363536c6b2c2d99b26cd8d9b04366c6b1ac5b34d6366c6cd829acd8d9b1b360b59b1b66c11b33669b0ad99b33614d6cc56b66286cb66c366c56cc8d969b362b594366c6cd86ad36366c1b36366c3596c82d9b1b361b2d1b365686cd8d8d9b1b360d9b1b1ac10
  decide +kernel

theorem part_lrrrllrllrlrrrrll : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrllrllrlrrrrlll part_lrrrllrllrlrrrrllr

theorem part_lrrrllrllrlrrrrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6b1b36366c16cd358d9b1b3608d9a6c6cd8d9b05b34d8d9b1b3609b3366c6cd0b666cd8d9a10d6a6b51ab4d86b9c2d7384db345d988ecc5798a74ba506b5368d9b0dce1b61d3a174ba4d6886cd8d9b0f31749ad1ab535a8366c6cd874b935a356a6c05b36366c3a5729ab51ab53582d9b1b361ad358b6644d9b1b361ab5356366c16cd8d9b0d5a6c6cd820
  decide +kernel

theorem part_lrrrllrllrlrrrrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c356a6ad1b360b66c6cd86ad4d8d9b04d9b1b361acd8d9b05b363668d9b1b3608d9b1b31b36366c16cd8d6366c6cd826cd36366c6cd82d66c6cd8d9b043cc5798a74ba51ab5356a1b36366c6cd82d9c6cd8d9b04d99b36366c16ccd9b1b342396cd8d615ad9b1b0a6d9c68b6b38505d2ba535a8d5a9ab4399ad8da17335a6d09ad9b1ce0b5b34d611ad69b0adacd853b3176628274ad4d6a356a6c3666cd8d9a16ccd9b1b309b66c6c2db33611b59b0aecc53a974a0b56a6b1acd86b669b0b5b34d84ecc5d988ecc57929d2e5046ad4d6366c3ace15d98a758af251d2b94d5a82d66c6cd87662bc94e95ca356a6ad41366c6cd8792ba5395a8d5a9ab505b36366c3a56a6ad46ad4d820
  decide +kernel

theorem part_lrrrllrllrlrrrrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrllrllrlrrrrlrll part_lrrrllrllrlrrrrlrlr

theorem part_lrrrllrllrlrrrrlrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d696d2366c6cd86cad90d9b1b361ab4d8d9b06cd8d9b0d66c6cd80b66c6cd86b2d9b06cd8d9b0d65b21b36358d9b1b360d9a6b1b36366c04d9b16b35686cd8b66c51ad2b5a4d9b16cd8a1ad4d6a356a6b0e5c9cb91cb94e5ca0d6a6b51ab5361cce6335a6b4419b362d66c366c56cd8a35b16b26cd8ad9b14366c6cd872b94d5a8d5a9ab506cd8d9b0e5c9ad16b4d208
  decide +kernel

theorem part_lrrrllrllrlrrrrlrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d5a6ad46b4d5a8366c6cd86cd8b5b10d9b1b361ab5356a35a6c1b36366c356a6ad1b3602d9b1b361ab5358d9b05b36366c36696c89b36366c366c6cd82d9b1b361b36366c10d5a9ad46ad4d5a8738e70ce71ce146b4d68b56a6ad439c7385b36286b539728e56a6ad436c5b626b66c2dce11b62b6c536cd16e70a0d6a72e51ab5356a1b62db136b16d88db15d29b62db14066ad4d5a8d5a9ad0e71ce15ad3972235a6b45ab53586ce70ad9cc50d5a9ab46cd86e62b6c53b315e628e95d29ab506ad4d8d9b0ec57629d2ba51cad4d5a808
  decide +kernel

theorem part_lrrrllrllrlrrrrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrllrllrlrrrrlrrl part_lrrrllrllrlrrrrlrrr

theorem part_lrrrllrllrlrrrrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrllrllrlrrrrlrl part_lrrrllrllrlrrrrlrr

theorem part_lrrrllrllrlrrrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrllrllrlrrrrll part_lrrrllrllrlrrrrlr

theorem part_lrrrllrllrlrrrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb669b0ad6cd3614db315d98a3b315d98a74ae50d9b1b346cd8d9b05b363668d9b1b360a6cd36366c6cd82d9a6c6cd8d9b051acd8d9b1b360ad66c6cd8d9a14d99b34d615b33669b0a0d6ccd856b666c29d98aecc51e4ae94d5a86cd8d6366c6cd82d9b1b31b36366c14d66c6cd8d9b05acd8d9b1b3428d671b3636615b3366c6cc29ad99b0ad6b36140e95d29ab51ab53561b3366c6cd0b666cd8d98535b34d616b669b08d6b3615b6629e62ba5074ad4d5a8d5a9b0d99b363585ccd99b0a6d66c2db3146d98af314e95a80d5a9ab51ad361ad66c2b5acd8536cc5798a3a574a6ad41ab53568d66c35b3856b6629d2ba51cae5356a06cd8d9b0e95ca6ad46ad4d8366c6cd86ad4d5a8d69b00
  decide +kernel

theorem part_lrrrllrllrlrrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllrllrlrrrrl part_lrrrllrllrlrrrrr

theorem part_lrrrllrllrlrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllrllrlrrrl part_lrrrllrllrlrrrr

theorem part_lrrrllrllrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrllrlrrl part_lrrrllrllrlrrr

theorem part_lrrrllrllrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllrllrlrl part_lrrrllrllrlrr

theorem part_lrrrllrllrl : start.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllrllrll part_lrrrllrllrlr

theorem part_lrrrllrllrrl : start.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a366365acd85b3359b09b662ecc474ba4d6839749ad1ad31b3359b0b666b3613c97923a5d26b40d9a72d33561b34d699ac0
  decide +kernel

theorem part_lrrrllrllrrr : start.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b36366c6cc2d66c6cd8d984d6b3616b66c235b316b66274ba43969ad1ad361ad8b5b136c5d88e9749cb41ad35a359b0d6c6b61d3a174ba4d681b363668e9749ad1ad360d9b1ac72d35a35a6c05b34d8d69ad1b360b669b1ad35a366c13671b363585b33669b08359b1b363585acd8d9b1b309ad9c2d6cc46b662d6cd84e5c86b4d8d9b0db1b61b174ba4d683596c9b63362e66c43669ac6b4d8d9b06cd358d69b1b3602d9a6c6b4d8d9b06cd358d996c86ccd9a6c3666ccd810e9749a6b4c6b3635a6b1b342d9c6b363584d6b345ad6688d6b3616b66274ba41cb4cd698d99b34d616ccd66c2758ba47662f31340
  decide +kernel

theorem part_lrrrllrllrr : start.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllrllrrl part_lrrrllrllrrr

theorem part_lrrrllrllr : start.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllrllrl part_lrrrllrllrr

theorem part_lrrrllrll : start.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrllrlll part_lrrrllrllr

theorem part_lrrrllrlrllllll : start.l.r.r.r.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrllrlrlllllrl : start.l.r.r.r.l.l.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b335b0d9b1ad0db31ad66836cc6b59a1b8366b466b98b1b34d8d68d9ae11b635a3672e135b3361b33580d69b0cdb1ad1ad626b668d9b606b66c366c3a741b62cd6c5366b16b35a2366b19acd689b3358da41ad8d8635b16cd89ae91d2db135a1b6358dac4d6cd1b360b56c6cd874ec116cd8d3a742db16a6b436b16b5a26b6366c172e4db1b6088d6c5a9cb691d2d35a1d2dac4d6c6cd82d69d36c116b9369b60b56a6ba435ad16cd689ae45cb6936c6889ad34d98db16b626b46ba4d82e5d26d1ad31ad39d0ba5a6b410
  decide +kernel

theorem part_lrrrllrlrlllllrr : start.l.r.r.r.l.l.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d2d6c4d68d749b0d99b16cd626d2d6c46d8b5b135c82db16a6b91d2e935a1b2e4db1b60b5b1a73a11369b1b361ae9362da646b4cb64e9749b45ae4d20da65b361cba4da2d6991ae4d8da636c5a9ad1ae93609b34d8d9b1b360d9b1b31b4cb640
  decide +kernel

theorem part_lrrrllrlrlllllr : start.l.r.r.r.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllrlrlllllrl part_lrrrllrlrlllllrr

theorem part_lrrrllrlrlllll : start.l.r.r.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrllrlrllllll part_lrrrllrlrlllllr

theorem part_lrrrllrlrllllrl : start.l.r.r.r.l.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrllrlrllllrrl : start.l.r.r.r.l.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b336c2db1ac4d6cc5ad99b08db16b6272e90db1ad1b35a26cd366c6b4359b1ad05b363636c6b0d6cd86adb023366c6b1ad626b668d66d816ad8b66c4e96b621b35a2d672d1366c6b46b6635a0b6c5ad626adb0d99b0463b315b6629ab946ae535a86ccdb30b59b1ac4d6cc5ad66c22db316b6272e911b662d6c4d722e5d26d1359a6b16d8d626b66c2d66d845ad8b66c4e96d88839749ad1ad346b62d9b13a5b623a5b626b419d2d6c4d7235c9b4366c5d29b62d6c46d8b535d209ad36366c39749ad16b4c8d6996cd874b6c4d68b5a6c40
  decide +kernel
