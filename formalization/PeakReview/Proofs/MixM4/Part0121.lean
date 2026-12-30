module

public import PeakReview.Proofs.MixM4.Part0120

/-! Mixed root 4, leaves 2375142 through 2394383 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrlrrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36363566c2d9b1b1b361366c6cd86cd8d9b05b36366c366c6cd82366c6cd1b3616cd8d8d9b1b08d5a6ad1ad86b64db382e744d5a16acd8d9b0d966ac26cab6542d9b1b1b3616b34d9a26cd8d9b0d9b1b360b5a6b4d6846cd8e366c6c2d5b3311b36366c366c2d9a6cc6cd3613655aa84
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c6cd86cd8d9b04d99a6cd85b33663669b342366c6c6cd85ad34d9a2366c6c6cd85b3636366c26cab6542d9b1b361b36366c16cd366c366c6cd826ad4d99b30b69b336611b36366c366c6cd82d9b1b361b36366c1356a6ccd985ad3666cc21b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05b33663669b342366c6c6cd85b36366c366c6cd826cd36366c2d99b31b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d8d66c36c5b626b4762ec4d682d66c6cd872e4d8e5a6b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361d2d35a356a6ac16cd8d9b0d69ac6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b043673616da272d1b359ac2d9ad139686d8d9ac2dc736136d85b88d99ac6cd8d85acd63669b3426d4b6c416e2f135a36c5d89ad0e6e16e278b91ad359b30b66cd984ec5c826b36359b0e5a6c6b4d82d9b1b361ad3635a6c11ad998b5acd84e5c8dd16c8d99b26cd8d9b05b3a26ad92d0bac5d89ad1d2d35a1acd8d9a6cd0b5a6ccd984dac5d88d99b34d85acd99b309b52ec4135a6c6ac6cb4d616cd8d9b0d69b1ad36082
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x74bac4d68d68d99b31726b42e9726b46b4d686cd99b30b66b3584e5c8d6cc5ad66c272e41366c6c6b3616cd8d9b0d69b1ad3608d59b1b1d2d35616cd8d8d66c23599b345b26cd8d9c6cd82e91b336668b64738d6366c2d5b13655a16b358d63969ac26ab4ab6542
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrlrrrrl part_lrrrlrrrlrrrlrrrrr

theorem part_lrrrlrrrlrrrlrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlrrrlrrrl part_lrrrlrrrlrrrlrrrr

theorem part_lrrrlrrrlrrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlrrrlrrl part_lrrrlrrrlrrrlrrr

theorem part_lrrrlrrrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlrrrlrl part_lrrrlrrrlrrrlrr

theorem part_lrrrlrrrlrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrll part_lrrrlrrrlrrrlr

theorem part_lrrrlrrrlrrrrllll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrllll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x738da6c2d9ce13669b36366c17335b1ad08e5cc5ccd9c26b64b5acd8436c71b385b4da366c6cd826cd8d8d9b0b66c6cd86cd8d9b04738e3670b66c6c6cd842d9ce16e709ace71ce0b5b3611ae70b7384ecd176621ce35b1ad82e71ad8d684e71ce1b36366c16d36366c6cd8239c6cd8d6c1738d6c6b609ce39c366c6cd82da6c6cd8d9b0413666cd8d9b05b3366c6cd09ad9b1cc2d6cd3611b64bacd84e979886cd8d8d9b0b66c6cd86cd8d9b04d9b1b1b3616cd8d9a366c6cd82366c6c6cd85ccb66c216b669ac2d6cd3613b345d988ecc5d989d2e4366c6cd86cd8d9b05b363668d9b1b3609b363670d9b1b360b666b1b36366c11b34d8d9b1b360b666c6cd8d9b04d99b36366c16ccd9b1b34208
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrlllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ce70b67384da6ce705b39b08d9ce16ce709b3639c7382e66d3610d9b1b34d9b05b38d99b3609ad8d9b360b6c6cd611b4da366c6cd82d9c6cd8d9b04d9b1b361b36366c16b35a366c6cd820b7385b989cda2e6e11b9c2dcc4d9ccd85b39c21ce366b0b71b36139ad85cdb08e71ad8d685ce369b426ce70d9b1b360b66c6b36684136c6cd616e39b09cda2de11b36366c6cd82d9b1b34d9b04d9a6ce366c16cd9b308736366b0b6c6cd6139b61736c23669b361b36366c16b366c366c6cd8273366c366c6cd82d9ac6b366c105cdc2dc4d96c8e66b35a173366b09ad6c2dcd8439b6173709b8b711b358d99b360b66b1acd9a136c6cd9c16d8d9ac208
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlrrrlrrrrlllrllll part_lrrrlrrrlrrrrlllrlllr

theorem part_lrrrlrrrlrrrrlllrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x72d3a5c8e5c9ad0dce16d89b399b0b673846e70b73135ccd85ae7082d69cb46b4d686d8b936b45b6236c5c9b5a2ec413a5d26b46b4d873359ad0b99b3584d6b616e6c235b34d85b59b09d98bb3105ad35a359b0d73616dc278bc47662ecc4e97482356a6b51acd86b9c2dce13b345d988f315d29d2e505ab536366c3b1762752e91d2b535a826acd8d9b0ecc5e6274b91cad4d5a82d9b1b361d2e935a356a6ac10
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlrrrlrrrrlllrlll part_lrrrlrrrlrrrrlllrllr

theorem part_lrrrlrrrlrrrrlllrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x733939c6cd82d99c9ce366c139725cce48d9c6c97334939c6cd87336705b8d9b0dc6cd82738d9c399b382e71b38738d9b046cd8d9b0d9b1b360b9b1b361b6366c1366c71b3616cd8d8d9b082d9c72736366c16ce6c26ccd92d691b34b649b6366c371cd82dc6e135a6b1b361b36366c16b59a35b36608e6c6cd86d8d9b05cd37826cd8d8d9b0b66c6ce104e67385b336709ab472ad9525acb66c2d6c935a3655b2a48
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b98b7384d5ce385ae708d96e6274bc90e6725ce369b09b38d92d9c6cd8d9b0472e4b97242db16d89b66c2f311d8bb13a5d21ce366c2d9ce1366c6cd8d9b05ce35b1ad08e71b4e16ce709b34d9b1ad82e66b635a104d6cd3616b669b09d98bb311ae935a1b3636364b66c6cd1b36366c136666c96ccd8d9b1b3608d65b25ad9217662ecc4ea5d23a5c9ad0d69ac6cd8d9b05acd8d9b1b3609b34d9b1b360b666b36611b3366c6cd0b666cd8d9a135b363616b669b0823656c9ac6b4ba49b2b64d568d731ae705d93b309d2b416ad4d8d8e969366c6cd8764ecc2e64d5a08
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrlrrrrlllrlrl part_lrrrlrrrlrrrrlllrlrr

theorem part_lrrrlrrrlrrrrlllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrrlrrrrlllrll part_lrrrlrrrlrrrrlllrlr

theorem part_lrrrlrrrlrrrrlllrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366b46cd60b66c6cd86cd8d9b04d9ad1b35a1ad397235a72e416cd8d9ac35a6b46b4d682366c6cd86cd68d9ad416cd8d9b0d9b1b3609ab4d6a3569ac35a72e46ad4e5ca0b66b51b361ad35a356a72d410d66b46b35a1ad397235a72e41b35a366b4366c5ad35a06b4e5c8d69cb90db16d89b366c2d73846d8b6c4d9b3616b9c20d69cb46b4d6874b936b16d88e5c9b58b6c405ad35a359ad0d69ae46b42d9ad1b35a1ad3968d69ad04e5c9b62db11ae4d96d886d2dce1357317336708da5ae485ad397235a72e436c5b626cd9b0b73846d8b6c4d9b3616e70820
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd6366c365b26b42d9b1b361ad35a359ad04d69cb91ad35c86b9365b988d6c85ad35a35a6b439726d8b6c472e4db16d88235a6c6d26d368d6c9ad05b2b64d635a4d56c9aad1b2e7135682365b26d1ad26cb64d96c8e65ce26b416e2d9b44d68d96b4939c5ce2732e711b93730b6731b39c13696b9209ad3635a4b5b26b46b490
  decide +kernel

theorem part_lrrrlrrrlrrrrlllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlrrrrlllrrl part_lrrrlrrrlrrrrlllrrr

theorem part_lrrrlrrrlrrrrlllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrlrrrrlllrl part_lrrrlrrrlrrrrlllrr

theorem part_lrrrlrrrlrrrrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrlrrrrllll part_lrrrlrrrlrrrrlllr

theorem part_lrrrlrrrlrrrrllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlrrrrllrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36359b0d9b1ad360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d69ad1ad39686cb935a36c5d89b8b7105ad35a35a6b435a6b472e4e5c826b4d639726b435a6b46e2d939682d66c6b4d686b4d8e5a6b410d9b1b361b3635a6c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11ad35a3716e272e439726b46dc2dc4d96c82d69ac6cb935a1ad35a365b272d04d69b1cb935a1ad358d9726b416cd8d69ad0d66c6b4d6820
  decide +kernel

theorem part_lrrrlrrrlrrrrllrrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad3635a6b435a6b1cb935a0b66c6b4d61acd8d69ad04d9b1ad3586cd8d69ad05b36359b0d9b1ad3608e6c5b89b2d91b34b71b361365cdc21b36c2d7136696c85b8b64e5a371cd85ce6c27362dc43716e26cb91b6366c2dc6cd6139b85cdc209b2d93968d973709b2dc4356c9ad1b2d42e5a6b46f0b71365b21cb935a39b85cdc26cb6410
  decide +kernel

theorem part_lrrrlrrrlrrrrllrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4d8e5c9ad0d69ac6cb935a0b66c6b4d686b4d8d69ad04d9b1ad35a1acd8d69ad05b36359b0d9b1ad3608db16d89b8b711b62db136cd85b9c21b8e6c2e736139b45b88e71b4e173366c26b6399ac2e71b3584172e4d97239726d8bb10e6e16e26cb646ce70b5ce1369ad85cdb0826e2dc4e5c8d9b3616cd9b09db0b6d10de16e26cb64736359ac2e6c6cd61369ae178db082e5c9ad1b70b6e13c5c86cb935a3c7361736c26e2dc410
  decide +kernel

theorem part_lrrrlrrrlrrrrllrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlrrrlrrrrllrrlrl part_lrrrlrrrlrrrrllrrlrr

theorem part_lrrrlrrrlrrrrllrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlrrrlrrrrllrrll part_lrrrlrrrlrrrrllrrlr

theorem part_lrrrlrrrlrrrrllrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361ad3635a6b416cd8d9b0d9b1acd608d9b1b361b36366c16cd8d9b0d9b1b3609b358d9ac35a6b46b4d682d9b1b361ad35a35a6b410d66b1b35a1b362d69ad06cd8d9b0d9a5b3621b3635a6c366c6b4d8366c6cd86cd8d69b016cd68d9ad0d69cb91ad3968366b1b361b362d69ad035a6b46b4e5a1b2e4d68ec5c9b8b641ad35a35a6b439726b472e4e5c808
  decide +kernel

theorem part_lrrrlrrrlrrrrllrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69ad1ad35a0b66c6cd86b35a366b4135a6b46b4d6872e4d68e5c9b2d905ad358d66b435a6b46b4e5a08d9b1b361ad35a35a6b416cd8d9b0d66b46cd6826b4e5a35a72d0e5c9b58b6c472e4da96d882d69ad1ad35a1cb4e97235a72e410d69ad1ad39686cb64e5c8e9726cb7106b4d68d69ad0e71b172e4d97206b4d8e5c9ad0d69ad1b2e4d68359b1ad35a1ad363969ad016b4e5c8d69ad0dc5b3a26b42d69ad1ad35a1cb936c5b6239726d2e904dc96d89b62dc46cba4da5b9c21ad367382d9b135a5b2174b93716c8e5c9b58b6c439ce1739c26e2dc46ce70b67384da6cd85b8d9b0820
  decide +kernel

theorem part_lrrrlrrrlrrrrllrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrllrrrl part_lrrrlrrrlrrrrllrrrr

theorem part_lrrrlrrrlrrrrllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrlrrrrllrrl part_lrrrlrrrlrrrrllrrr

theorem part_lrrrlrrrlrrrrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlrrrrllrl part_lrrrlrrrlrrrrllrr

theorem part_lrrrlrrrlrrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlrrrrlll part_lrrrlrrrlrrrrllr

theorem part_lrrrlrrrlrrrrlrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b346cd8d9b04d9b1ac6cd8d9b05b34d8d9b1b3608d66c6cd8d9b05acd8d9b1b3609b3366c6cd0b666cd8d610d66c6cd872e4e968d5a9ab505b36366c35a6b46ad4d609b36366c35a6b46acd82d9b1b361ad36366c11b36366c3569b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrlrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b363668d9b1b3608d9b1b346cd8d9b05b36358d9b1b3609b34d8d9b1b360b59b1b36366c10d5a9ab51ab4d86b9c2d7384d6ce3616d9b08ec95e629d4ae9416ad4d58d9b0dce17627662f311d2ba5395a826ad4d8d9b0dacd85d989d62e91d2ba5356a0b66c6cd8798ba4e5a356a6ad411b36366c35a5ab51ac2d9b1b361ab5356a359b04d9b1b361ab53563616cd8d9b0d5a9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrlrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlrrrlrrrrlrlll part_lrrrlrrrlrrrrlrllr

theorem part_lrrrlrrrlrrrrlrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd1b36366c16cd8d9a366c6cd826cd36366c6cd82d9a6c6cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d66b46ad35a82d9b1b361b358d9ad046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361ab53568d9b05b36366c359b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrlrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9a366c6cd82d9b1ac6cd8d9b04366c6cd86cd68d9ad416cd8d9b0d9b1b3609ab4d6a3569ac35a72e46ad4e5ca0b66b51b361ad35a356a72d411b36366c356a6d0b66c6cd86cd5a366ad04d9b1b361ab5356a35616cd8d9b0d5a9ab51ab4d6082
  decide +kernel

theorem part_lrrrlrrrlrrrrlrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrrlrrrrlrlrl part_lrrrlrrrlrrrrlrlrr

theorem part_lrrrlrrrlrrrrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlrrrlrrrrlrll part_lrrrlrrrlrrrrlrlr

theorem part_lrrrlrrrlrrrrlrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361acd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd1b36366c10d9b1acd686b4d635a6b416cd8d9b0d69b1ad35a09b3635a6b0d9b1ad35a0b66c6b361b3635a6c11acd68d69b0e5a72e472d3b1720b66b1b361ad35a35a72d04d69b1b361e2f139723a5d26b416cd8d9b0e5c9ad1ad35a082
  decide +kernel

theorem part_lrrrlrrrlrrrrlrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd6366c35a6b46b4d682d9b1b361acd68d66b41366c6cd872e4d68d69ad05b36366c35a6b46b4d82366c6cd86b4d68d5a6c16cd8d9b0d69ac6cd826cd8d9b0d69b1b360b66c6cd86cd8d9b043969cb472d39721b8b71397237385b627368b9b8416b4d68d69ad0e5c9ad1cb93716c826b4d68f1789cb90e5a6b47370b713716c82d69b1cb935a1ad358d96c9cb411cb93b1748e5c9ad0dce16e709ace71ce0b673846b9c2dce1359ce39c16b9c20b5a72e46b4d686d8b936cd16e6236c5d26d9b0b738413a5d26b46b4d61b38d9a6cd82e66b35a1359b35a16b66b08d6cd3585ad9a6c2799a2ecc416b4d68d69b0d9b3616b9b09b68bb11d9c2ecc4ea5d2082
  decide +kernel

theorem part_lrrrlrrrlrrrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlrrrrlrrll part_lrrrlrrrlrrrrlrrlr

theorem part_lrrrlrrrlrrrrlrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd6366b0d69ad1ad35a0b66c6cd86b4d68d66b411b36366c366c6cd82d9b1b361b36366c1366b46cd686b4e5a35a72d05b36366c35a6b46b4d6820b66c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366b1b3582d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlrrrrlrrl part_lrrrlrrrlrrrrlrrr

theorem part_lrrrlrrrlrrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlrrrrlrl part_lrrrlrrrlrrrrlrr

theorem part_lrrrlrrrlrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrrll part_lrrrlrrrlrrrrlr

theorem part_lrrrlrrrlrrrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4ab5a54ab5c96b9255ad92e92a54
  decide +kernel

theorem part_lrrrlrrrlrrrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a35a35b26b42d96a72e46cb646b2d935a84d69ad1ad36872e4d7235c9ae4172d35a39726b90dc5c9b8b46d2d936c5b88235a6b46b51b2d935a16b64e5d235a6b90d9d16cdcc26b642365b26d8b646cb711b36c35c2d96c86cb4d968d9b16c8dc5b26cb416b4ab65b254365a9b8b91ace62d91b2d4d5a16ad3968d968d5a6b426cb4e5a366d85b89cda2d90dc5a6cb46e398b64e6d85b882d69ac6cb4e5a1ad358d969b2d046cce70b59cc4d69ce39c16d35cc235a5b39c272e4b66d3843671b2738d9b05ace6e09cce4b667242d71cc5b26d35cc2dc472d92e66b36135a5ad9b086cb9b84d96e23671c96c846ad3968d9b16c8d96c9b2d0b5a6b1ad35a1b2d35a13596c956cb4a82
  decide +kernel

theorem part_lrrrlrrrlrrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrrrll part_lrrrlrrrlrrrrrlr

theorem part_lrrrlrrrlrrrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636369b0b66c6c6ad361366c6cd86cd8da6c16cd8d9b0d5a6ac6cd82366c6c6b4d85b36366c366c235a6d1ab46ad93685ab4d5c8d696ad43716e26ad09b2ad950b66c6c6ad3616cd8d8d59b09b36366c3566ac6cd82d9b1b361b36366c11b363668d9b0b66c6c6cd8d8474ad3ac57235a5ab0e5c9ccd9c16b64d6ce09d2b42d5a6ad1b361b64ecc2dd135684d956ca84
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrllrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b398b67384d99ad385ccd69b42369b985d3c88e672738d9c16ce364d9c6cd8272e4b97242dce16d89ae6730b5ce11b9c2dcc4ecc5e621ce35b1b42e71b4da139c7386cd8d9b05b36366c6cd8239c6b6385ce369b42738d8d9b1b0b66c6cd8d9b0413666cd8d85ccd9b1b309ad9a62db33611d3c8b646cd8d9366c6cd82d999b26ccd8d9b04d96c96b6485ad9a6c2dacd84ecc5d988f31749d2d0d9b1b361b36366c16cd8d9a366c6cd826cd8e6366c6cd82d99b1b36366c11b336366c6c2d66c6cd8d9b04d99b3636173366c6cc208
  decide +kernel
