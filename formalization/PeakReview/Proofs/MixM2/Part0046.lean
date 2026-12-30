module

public import PeakReview.Proofs.MixM2.Part0045

/-! Mixed root 2, leaves 810351 through 828057 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrrrrl : start.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d9b1b360d9b346cd366c0d9b346cd366c1b6366b0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9a6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd83669b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd8036c6cd61cda1cda386cd366c366c6cd835b346b366c0d9b346b366c1b4dac06cd366c366c6cd835ac6cd366c0d6b1b34d9b06cd6b0366c6cd86cd8d9b06cd366c366c6cd81b34d9b0d9b1b360d9b346cd366c00
  decide +kernel

theorem part_llrrrrrrr : start.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b360d9b1ce1b361b36366c0d9c731b361b36366c1b34d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80399a6cd86cd8d9b06cd9a3669b3606cd9a3669b360db1b3581b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd366c366c6cd806cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b34d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_llrrrrrr : start.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.r.r (by decide +kernel) part_llrrrrrrl part_llrrrrrrr

theorem part_llrrrrr : start.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.r (by decide +kernel) part_llrrrrrl part_llrrrrrr

theorem part_llrrrr : start.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r (by decide +kernel) part_llrrrrl part_llrrrrr

theorem part_llrrr : start.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r (by decide +kernel) part_llrrrl part_llrrrr

theorem part_llrr : start.l.l.r.r.ok :=
  Work.join start.l.l.r.r (by decide +kernel) part_llrrl part_llrrr

theorem part_llr : start.l.l.r.ok :=
  Work.join start.l.l.r (by decide +kernel) part_llrl part_llrr

theorem part_ll : start.l.l.ok :=
  Work.join start.l.l (by decide +kernel) part_lll part_llr

theorem part_lrll : start.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4ad696d68e364c52b666c6cd8d8d686b51ad6266d3639d4366c5b235b49af11d93b3c21b4ec3669cd82e6cd10f4575b228dc566d3668ac495b398b59b3613b45cd7308ecd39b8275b2766c10e71a6e361b3634e6c6d05b38d366c6a235b345d49d6a2d1e9d13a1b36394d9b1ae43669a9ad35b20b669ca6ad510f4b4574a39c69b3635159b3634d9b1a2b12d66c6c6ad3b0d8ba646b61ab1b4d32ad49294
  decide +kernel

theorem part_lrlrlll : start.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b8dd13763b360e9d0e9b510ad99b1a6b36358d1aad51ab549a6cd3633664d55aa35692539e16d6368da6d0d69a46ce2d66b1a856b358cb528
  decide +kernel

theorem part_lrlrllrl : start.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e3c370e6731d8c6cb35836731cc6b4d30f1e1e3c1b36399b0d669cb3581ad399cc3a98371b1f0e781d8d3b1b0d9a4ec67670d61ce334d9a681ccd8e673835b19ad3a03b1b347361b4d35276364f3873343b1d86b1cc9ad68d98e606cad4d4d5b2c6b506b4cd69d0d1b63668e6c35a9cc4d59ab1aa356a6a60d5a5672b1ad335a62d1ad0
  decide +kernel

theorem part_lrlrllrrl : start.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b335939b19cd88d67361b1ace6c30d66cd866ce626b33590d3566cb1ae62d46acd6139b19b89e2d1b36c34d9b6139b46c73886d8d6c2e7139b45c8d9b1b319b363589ad8d9b0cda6d105acd8e659ac35a6acd608d99b361b1b34d9b0c6cd3366986cd336649b36366c35b0d9b1cd86366c6cd86d86cd8d9b0d8366c6cd86c6cd8d9b09b33634d99b181ad1b33662d93665a8d5939c6c5a9b36366c2d646b4b3665a08d9a6cd85b26cd2d46ac9b3639c2d9366c6cda16cd2399cc5a6cd362d05ad335a626ccd98cd9993566a8d5692d5a990
  decide +kernel

theorem part_lrlrllrrr : start.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7ce1e0ee39c36760ee1d61d8e80f8bd8781e71e38f078e398ee1d878e00f867b8d836ecc06e679c1cec1d8db09e38f30f19d9c0ee3706e66c1d9b0e6b36003a73c3b1e0d9d836d1cd8472f1c3b1e1e6c6e03e19b3639b0d9b1b3607c3671ce1b38d680738f1ce84dc793c5d8ec0f61d8db00d6cd8738c6d8e61b4cd49e6364e5ce370738d836c786c6b26cd8d8d9901d366c6d9b06ba86d4d6a23c7873689cd99b0da68da9ad0d69aa40
  decide +kernel

theorem part_lrlrllrr : start.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.l.r.r (by decide +kernel) part_lrlrllrrl part_lrlrllrrr

theorem part_lrlrllr : start.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.l.r (by decide +kernel) part_lrlrllrl part_lrlrllrr

theorem part_lrlrll : start.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.l (by decide +kernel) part_lrlrlll part_lrlrllr

theorem part_lrlrlrlll : start.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4e68d68e6cc6d0e71b3344d9a6b1e3a639c8e668763c39c366c6ce1ac36c761b33635980d66c6b1b29b3359b0d9973340d5a66d5361a8d9b46cd366c35a1b8da61aad65356a86b356a2734d35a68d9a91b2d3350
  decide +kernel

theorem part_lrlrlrllrll : start.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b358d366b1b50d69a74d83966b1aa6ad0e65a4b5b1b46d8d878f06ace958e665d3632366c6ab9c786435a6c760738bc4d68d69b38c6ccd869c84
  decide +kernel

theorem part_lrlrlrllrlrl : start.l.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b356a3c71b16d8ec39b1e08d9b1aaf19e310d9ab1abc6691b3636a83c65d8e26d8f0b9cc77046cd8e6c366c6c6cd82e71b1ad8d8d846b539978c8ec786d8ec17363b0db1b473608770f0bd19366cd86db05d9a3b3608d6c6c76361d38f05b3636368d9a6c6c2356a78cb94738f0e62db1b47361b63639b040f19b1cd8e6c36c781b3635a1a6af1e1e30d9b1acd831ae668d96c34ea6b66c186ce36356c6c3a6cd874d9b039c69b8d86cd8d39b1b0399c9ad1b4cd98364da6c6c6db0e1b3634d6c6c369a74d81ad3639686c82
  decide +kernel

theorem part_lrlrlrllrlrr : start.l.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d3b0b6784e96d23669b14e65b2763c2db1e11cd8db0dc782d9c6c6ad8d84365a9b2d1b29acf1c5b23669738e20db16ce626ad46ad94a6b366c2e744d568d569436c71ad1b269ad8d4d12
  decide +kernel

theorem part_lrlrlrllrlr : start.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_lrlrlrllrlrl part_lrlrlrllrlrr

theorem part_lrlrlrllrl : start.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lrlrlrllrll part_lrlrlrllrlr

theorem part_lrlrlrllrr : start.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d58d6a35a6c6c3669b361b3561b5a366c0d96a72d1b29ace65b236696e321b358d366c6d40e65cd89cb91ad8d4d3990b9b19ba31ad8d36c6c36781ad3635a1356cd1b361cdb074d6c3c1b36359b0d59e8cb50d66cd86cd83666cd1b3586d6366c076c2e4f168d6cd1ad366c1a74da274d9b3433d105aba9ad8787a30d9b1cb4d608
  decide +kernel

theorem part_lrlrlrllr : start.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrlrlrllrl part_lrlrlrllrr

theorem part_lrlrlrll : start.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l (by decide +kernel) part_lrlrlrlll part_lrlrlrllr

theorem part_lrlrlrlrl : start.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8d8d939b61b360d9b1c9b363c7603671b26cd8e43b34da684dc6b361b39b06cd8e78366c7381cda366c366cd8366c763c1b363c780766c6cd86d8d68dc6d03b3363669b1ad00db336346d99b361ad81cd98e6d381cd9b1b2369b36341e3669b342756cd86b583b536839cc6d839b36366c366c6c1b66c6cd86b4d9b01da3666cd86b43b46ad9b0db203ce1b4d8da6c366c6cd81bb0d9a6cc6b46cd3680366c5b26a6b4d8b66c4e65b21b362d9353665b3626ad0399c6cd86cd8d8f1c1ab651d5aa279c369b1b361b36360dd1b363986cd8d66b0d9b1b036ca78ad694369ccad5446b4b4d4d65a6a0
  decide +kernel

theorem part_lrlrlrlrrl : start.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38d4d9b1ac366c729b36369720e669b38e50d9b364c4cd9b1b1ce361b3635c8d9b1b41ce36399b0d9b1d2d1b3635a07336366d8d866db1b60c39a6b36c70d41a35a9b46e29b36a399d385ce21b2e7135c8da6b4535a9ab991d8f0db1d82db1b36106b4da36535c9ad1b4a1cdb0d8d9335b1cd86b51ad26899b363696b988d9b1ae4366d1b3c62f19d8f046cd8e5ad20da6d46ce70b711b363696b9886ad9365ce23b1d86d8ec16d8d9b08d9ad4733c70bb1c6d8ec103678c733a781b36361a74d68d9b1b360c763c3b1e0db1d86cd8ec0d69ac72e434d731e33b1e06cd8d66b41873a37836738366c6c3536c6b361d68db3606d3b0d9a6d81cb4e5e235d21a830
  decide +kernel

theorem part_lrlrlrlrrrl : start.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b361acd60d99b361b361b3366c366c0d9b1b361acd61b36366c35a72d06cd8d9c366c366c6cd86cd80e6cc6d366c6cd83474ece61874d98d6c6cd8db0730da6d9c6ce0d0399b0d9b1b361ace5a1b36366c366b06b366366c366b1b3606cd8d9b0dc5a73b0b90d9b1b4d878cb53ad1d6c173c20d9a6cd86b3586ccd9b0d672d01ad98d9b1b360d3a6b3668639b34d9b0675ad08ec7a1b1d63ac39d81b36366c1c9ccd36b1e1e8e0d9b1acd8391b398d9b1b360d36cc6cd8d9b06068
  decide +kernel

theorem part_lrlrlrlrrrr : start.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b363635a369b1b46e70b64366c6cd86b4d686cd8d9b0dc5a6e8b90366c6a6cd8d686d36365366c6d8b640e69cd1d38d934dc6b6361a1cce66c983535a6d1ab64738e70b9c46b4d8d96c8d9a5cc86cd8d9b0f196c9d8eb0b9e10d9b1acd86acf1c5b206ad9368e714d9ad4733b1e0b9d10d97389ae46d38a6b5357323b1e1e385b639b081ce3639c364d3669cce61b36361a35a6a69b66365b0c3a6d1b1b269ccd8d93418
  decide +kernel

theorem part_lrlrlrlrrr : start.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrlrrrl part_lrlrlrlrrrr

theorem part_lrlrlrlrr : start.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrlrrl part_lrlrlrlrrr

theorem part_lrlrlrlr : start.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r (by decide +kernel) part_lrlrlrlrl part_lrlrlrlrr

theorem part_lrlrlrl : start.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l (by decide +kernel) part_lrlrlrll part_lrlrlrlr

theorem part_lrlrlrrll : start.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d68d9a6cd82f13ab5a168f46726d68d9b0dd839ad87072cd6397272d05d4d69b3609abd19c8d9b1acd60bd6843669b361acb99b1aa1cda1ab5a356c8ec1b2b946b36366c6b439c6c6b4c738d99835a6cd1aad4366c6b361b34d4f1c731b38b941d4daa0d996ce20
  decide +kernel

theorem part_lrlrlrrlrll : start.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9c6c359b361b836c6ce706cd68dc0da6c6cd87368db1b3606cd8d8e70d9b1b361cec03b36366c366c6cd81e66c6cd80f31d1d8e1b69c3b4d836c6e606cd9b1b361b36366c0e6cd8d9b00db3986cd8d876c36c6c1b3639c6ce0d9b1b361ba0e6ce61acd9b0d81d9b0ecd8d9b036731b1db1b3603b36366c366c6cd81d6c6d0eb4d9b0d66cd801cce63d3a1d1d8e0d6cd8d9b0d9b1b381b366c6cd86cd8d9b00366731b33616b4d689b38b51ad2d664d686ccd36668b6669b3344d66b16cd88d5ad26d40
  decide +kernel

theorem part_lrlrlrrlrlr : start.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e39b0e6d839ad86b6361db0da6c0e76c6d81b4d8f381d9b0ecd8d983b1d9b1b3600d9b1cce61b66c731b363435b36366c366c6ce00dd87c1e39b0db60735b0e3b18d6c6c766d07366c3b01b36366c3b363364766c731b36300e667325b38d367189ad2d6a46d4d86ad4b666733135a5ab52366c0
  decide +kernel

theorem part_lrlrlrrlrl : start.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrlrrlrll part_lrlrlrrlrlr

theorem part_lrlrlrrlrrl : start.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d66b0d9b1b361b358366c6cd86cd86cd8d9b0d9b0366c6cd86b4d686cd8d9b0d969b8b641b36366c366b0d9b1b361acd680db34766c3987663d1a1d8d98db1b3635b06cc36cc6d66cd8340d9a366c6cd86cd86d68d9b06b4d9a366c39b3606cd8d9b0d6732d4366c6cd86cd60d9b1b361b3586b366c366c076c33c4f17235ad1ad366c1c9d358c74d9b3434ed8413666cd86cd86ccd98d9b06b6366c35a6cd81b36366c366c366c6cd86cd8366cc6cd86cd6366c074e639a3a75cc31cf181b8d86d6366c3d0dad870d99b346cd86d6366c1ad366c36b603969ac75ac33c4f45a0d0
  decide +kernel

theorem part_lrlrlrrlrrr : start.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c35ad1b360d66cd1b361d366c0d9b1b361b361b36366c366c1b36366c366c359b361b3603a69cd1d98e63cc6c0d9b0dad867a31ad68d9b0ed839b361e06b363969ad04db1b361d9b06d9b0f41b366366c36b1b360da6cd86d9b01ccd8e69cc1b3872d3b619e2366c6b3608
  decide +kernel

theorem part_lrlrlrrlrr : start.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrlrlrrlrrl part_lrlrlrrlrrr

theorem part_lrlrlrrlr : start.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrlrlrrlrl part_lrlrlrrlrr

theorem part_lrlrlrrl : start.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l (by decide +kernel) part_lrlrlrrll part_lrlrlrrlr

theorem part_lrlrlrrrl : start.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x733c636c6359ac2e9ad135a76c33986b36359ac176b42359b1b1d366c3c1ad8d35b1b0e69cd81ae4d68e5a16b4d9a3669ac2366c6cd86cd8d4d9a86ad93686ca6b2b54d50
  decide +kernel

theorem part_lrlrlrrrrl : start.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b63666c36b61b6366c0e69cd86cd366c0ec761d9a6cd81d9a6cd03a71cc763b0e706d9a6cd86ccd9836cd366036596ccc9ab663589cad46cd4d83669ad8d15d8e8a6b4ab550
  decide +kernel

theorem part_lrlrlrrrrr : start.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d68d9b1b1b0d9b1b361b35a1b36366c366c0d9b1b46b46cd8d8d6836b4c7346d4da0d3669b1acd86cd68d9b0e9b3606cd8d8d8d9a6c1cb935a1366c6cd86cd86b4d9b0d9b06cd8d9b0d9b0d69b361b3606cd8d9b0d66b4366c6cd86cd68366c6cd86cd61b36366c366c07a6398f268db3631cd1d6c70f1a06cc6b6366c36b60e9b361e0d69b361b361ad8d9b06b3668d9b0e6cd80e5a72d1cb93c5c82369b1b46b46b36356a365b21b36366c35a6b4366c6cd86ad365b206d3635366c6b435b26d1b29b368d7316e2073539b30e69a9b68e60e6a6cd9341a9b363635a35a6c6c366c6cd86cd61ad366c366c0d59ad1aa6cd5a8d997321b3635366c6b5036673631cb91b4d4d36608
  decide +kernel

theorem part_lrlrlrrrr : start.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrlrlrrrrl part_lrlrlrrrrr

theorem part_lrlrlrrr : start.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrrrl part_lrlrlrrrr

theorem part_lrlrlrr : start.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrrl part_lrlrlrrr

theorem part_lrlrlr : start.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r (by decide +kernel) part_lrlrlrl part_lrlrlrr

theorem part_lrlrl : start.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l (by decide +kernel) part_lrlrll part_lrlrlr

theorem part_lrlrrll : start.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4d69ad0ad5ce36369353699b33631ad51aad49a28
  decide +kernel

theorem part_lrlrrlrlll : start.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad336731b0d699b3670c399b48e66b269b336492d9cc6c6d8d86e366d0cd9ae186b636366c6c367319b398c1b38e5c9b1cb43639c6b4d8e5c9ad06c3666b61b363685b36366c6cd608d99ae4d68d686b1b38e35a6b46b4304d9a5b3626ad46b4b646ccb25b4da2d9b13568d9ccc5ae366c2732e64369c5b4da26c6b4d8d68b508d99b1ac72d8d1b351ab35496cce62d99ac4d5a8d56a48
  decide +kernel

theorem part_lrlrrlrllr : start.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad4d9b4c35a6ae6435b1ada61ab434d65b26cd8ce646b4d96c86cb66c4d6c8d6a1371cc6cd8d9b0db07339b18e6c6e381d8d68d9b386c39b361b366c360d9b19ad31b370d6c366c6c0731b398cdc4d9ac66c8d9b19b3626cd8cd9b10d9b1b3616ce26b6366c2d91b366336693666cd866b635b08235a6ada46b46b5266b63696d88d69b2d90da5b631ccb67186b2d690d61ab99356c8d5a8d6a4b997326cb646cb5a4d997321cb6935a5ad88d65aa10
  decide +kernel

theorem part_lrlrrlrll : start.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrlrrlrlll part_lrlrrlrllr

theorem part_lrlrrlrlr : start.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7366e70f039f0e3cd6c1ed00dd38ec4f46db1d836b40399cdb2274e5cd731ce0f35cc07636738e7839d006d36c3669b360da758366c9cd9a84f1c73636c1cd8db0d9ce1b39c06cd99b0d9acd983b86cd96c1e366d40e66c6cd639cc1e9c366c6cd801ce364d731b666c1ba1cadaa20
  decide +kernel

theorem part_lrlrrlrl : start.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrrlrll part_lrlrrlrlr

theorem part_lrlrrlrrl : start.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4f19cce0e669b36366c0d6b436669b38d44d64d99b1b361b33663666c1b4d35b30d9b1b364172d3666c36731b363670346cd8d9c366c6ce0d9c763b0cd86b8ec7466cd02d99a74e3b0e9c10d9a6d3661b34d9ce06cd3986cd8d6936c9b36426b31b336366c366cc6ccd8366e1b3360d9b1b31b36366e06ce35b0d9b1cd80d9b1ce3b31e6c0e4dd8686cd8ec7179b0ec26cec760d981b3cc770763b0798d8366b34366c79c3b0ec760d3cc770763b06c07363a39c6c760d673a3a760dd06d34d966c035a60d72d19aa6ccd1b8cd98da66cc370d95b513599a0
  decide +kernel
