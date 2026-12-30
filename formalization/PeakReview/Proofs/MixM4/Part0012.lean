module

public import PeakReview.Proofs.MixM4.Part0011

/-! Mixed root 4, leaves 234951 through 254831 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrrrrrlrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8db0b71b36839b1b85cdc0ecd86b9b41b68ce6e035b36706738d6c6b606cce6c3399b636c074d9b1b361d9c3ce3700f2d1b3366d35b0039973472b61b8f2395b0736362db873a38371c5b8dc70366c6cd874f306e66cd86e606b66368b71b68e00e59ba38ba47662f28f38769d074f3069e7470c1b5a359b8cb90366c736361b8e70e639ae61b670dc1b8dd1c07336371b1cc36e1b87386d399b3836c71b836e1cb00dc717361cadc1b38b7436716e0734dc2d9d3a0dc6c5b9c0db35a1a6d399b381ab5ac339cda01ad38d69ad0e57391ad86d8e2e74c367173901b568e66e8e2e90e6d41ccd98d9a736360d6c6b61ccd8dc6c7300
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrrlrllrl part_lllllrrrlrrrrrrlrrlrllrr

theorem part_lllllrrrlrrrrrrlrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrlll part_lllllrrrlrrrrrrlrrlrllr

theorem part_lllllrrrlrrrrrrlrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1aba63666730ed31d99a0eccc76870eccd1b699acd8d9b01d9b1b30dccd9b1b3601d3ad9b1b8d80ea75b3635b0074eb66c6d03a96b66c6d03cbac7606eb63403ad86c76c36c1d8e39d076668dad9b1ad036cd8d986ed380ec9db33607658f580ea7b3076662ecc1f583a5d00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x75b363661abb1b360793b330753b330c3b16b5b1b06d8bb4c1d2eccd0d76606ecc35d0e5cc6e06cd98db0bc786e136696cd88d6c6b61ce366ac1d38d6b606cd8d9b0dd1b1e61ab5356a0d9b1ad1b4e366c036669ad16d3366c6cd81ad368b99b36366c06b670b666cd8d9b0356b16b66c6b400d5d6736c0e7339c0ecd8d86d9b1b303b38d1ae6cc1ba81acbc8d7435d1ac35c6b1b360d9c5a9ad4738da8d6c3671b1acd4733581b32d35a35b1d86b35636c00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrlrll part_lllllrrrlrrrrrrlrrlrlrlr

theorem part_lllllrrrlrrrrrrlrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1eccd1b666cc19d4ecb423b45b3366c6cd81ada2d6b635b01d99d8e8375a074bb363583975a6c0d76366c1abc606ccd9b0d6cc335b1b361b36366c0d66ce1b586735a36cd80e66d866cd8d9b1b3606b4e8b66b6366c03671b31b336616cd8d9b0d99b386cd366c06ccd98d99b30b66c6d1b36366c06b66c2d66c6cd8d9b0366b45ad366c6cd800dae6cc365a73839d60eccd986d9b1b3061ad8b6d360d6c5d835d86b835e61ae875cc37035ac6c5b389ad47368d8e6c366b1b1b3606b36635a2da66cd8d9b035a6c5adad0399b616cd9a6cc1acd8b6b400
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d3ac333b3639e074e6c6e06b66c6cd839674d9b01acec6cd836669e3c0eb6361d9b1b300d9b1b16ce9d0738e2e6e06ccd9ad0b99a6ce366c0d9a6b617336c6d806ccd6c2e66d8db03669b616ba740ecd85acd9b1b36075a2d6b636806e38b94d9b1b616d8d88e6c6c6da35ce1b0e78e03c786e173c389b35a366c2d9b31b611b636c366c39c6c36c6d1b4d86e38e8dc787981b36366c3a66d8e003b346b706e873a276371b83c5c3b3635b079b1b03cd39c1d3c1cb66c6cd836678d9b006ccb94e71b16ce2369b85b389ad8b5b10d6ad1cad3665b3206d8e3666e706b703b1c6e668e8366c6e36398738d8d6ce61bc1d8e00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrlrrlrlrrl part_lllllrrrlrrrrrrlrrlrlrrr

theorem part_lllllrrrlrrrrrrlrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrrlrlrl part_lllllrrrlrrrrrrlrrlrlrr

theorem part_lllllrrrlrrrrrrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrll part_lllllrrrlrrrrrrlrrlrlr

theorem part_lllllrrrlrrrrrrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x737319dad83b0ec71cec06bc6d9c1d8ee06e981b8d8e3cc761dc3b03978e19e6cd836e0ec761ceb006aed2683cec331e71ce187899b5d8d9b0746ccec760eb4e81d698cecd8da1c0e0
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrrlrl part_lllllrrrlrrrrrrlrrlrr

theorem part_lllllrrrlrrrrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrrll part_lllllrrrlrrrrrrlrrlr

theorem part_lllllrrrlrrrrrrlrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cdd0dc35b1ad874e366b073a35ad80e71d36c1b3706b98d6c366cd1acd5a83a71ad8d6c036e1b1cc74e8d6c6b60dc71b0d9ce872c1b39c39636c6c36c6d86cd98d9b6381cdac370d9ce81ce36c6d8371c6e00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x73a366d0db4736c0d9c371b1ce39d07239a738738e706ce668d671ce3981cda8d86d368d673839b61b4db0371c0d6734734e686cdb0db1ad81cdac3706d366c39b0e71b4da0e71b0734e7439c6366c78f078d8eb61dc0356ad1cb4d686cdad039a7386d31ad8d730d9b1e3606d4d66a39b00e6e1b866d989b3968e9c72e4366b5a0e4dc6dac1cdc186db0e6b583c6da8393671cdb0dc1a369c6cd8e3661ab8d68ecd8746b6381cce9723a746bc337106e386cd6b436b46cd9a0db51cd5ab40d980
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrrlll part_lllllrrrlrrrrrrlrrrllr

theorem part_lllllrrrlrrrrrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b66c6cc36676c3b03a9d9983a9d99a1c35ad3586d366c36c39c6b636c07636c6c3a71ba074ce71ce1b8e741ad8d9cc366c763603cd1b39c39a6e0d9ad86d8d9cc01d4d66e1b361b35b0db1b3980ec6d8d9b0e6c399ad8db00db8ccd9b1f0d86cd8ecc6dc01d2d9b86e31ce366c366c78d800
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrrrll part_lllllrrrlrrrrrrlrrrlr

theorem part_lllllrrrlrrrrrrlrrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d8d9b34359b51b35a6d80e6ad5a1cd5b303718e6cd61b58d9b341b6b0e6cd681b383738746b63a1d93a7473b03b34738dc074ec3cc7703ae363c7074e6e1cf006d8cdc4d9c6d878e1b272db8390e738746ccd366c7383996e301b6359ab9437072b63568db361e61adc3a0db16d86b8b61e4db683cc6db00e9d1cb6c38db861ae4d72396d68791cb6c3a039b5a1b80e9c6cd8d6c1b635cc366c1b36c6d839d86c1ccdad1d8366d3b0366c6d36639b06ce399a6cdc039c72b6d0d706acd635c65b61b32db01d4d9b343ad1b369b600d731b986cd9b0e66cdcc36c06cd9c399ab8d60e761d4d78c00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b5ad0d9b35a0dc6dad03936d1b5ac1cdc1a3666d1b363639371b1c86cd8e3568dccdc1ce3706b70dc701cba36c5d23b1746b66b60d35b6181b8e1d38d99c8d69d1ad8d8e8d9c0d9cb474e8db85c8367039c6d8db06e8d86ce70e61ae635cc359b386d8e35a6c6cd80e9b61ccd5c6b06e8e9ad60369b46cd8d9b6381b8d9cc35ba00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrrrlll part_lllllrrrlrrrrrrlrrrrllr

theorem part_lllllrrrlrrrrrrlrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x734e9d0e718d9b1e63c1e363b8780dad1ad3665ca1cda0d9ab1b36c706cd9b0d59acd40e69ce1b4e706cd9b0d9b1e3c0736b43706b6366c366b1b35680d5d6c3ce0eb6361ae6b03b31b6c1ce81e2e4d96e366c16ccdc30d6c66cd8c7698bacd10e9726cd8da2dc711e70ba4d9c6cd86cd85ce39e08399ad9b0ec1ccea706e3636c6e1ce0d9b1b61b38d9c355b2c3a71ab50074ec334f1e1d6d83b36075b0d8ecd86db00e5c9b6362d9b11cb936d16b621ab95a8e5a6cdc2d9c41b3b1c366c359ce361ab4e59ac00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ace70e71ce0d9ad1cce66c0dc70da6d86b39c1b6c366d81b8e0db1ad874ec1d3b0c74ce63c9d390ecc7391d3b301b398da1ce3c70e71d3b03969d34f18734e63b638739039b686e0366c6cd61b4e366cd06d8db0e66b606cd8db1c738371b1b5a370e70399b36c36c1cd730738e70d69cce61bb06e70f00d9b346b39c6c1ae63743669b638e600
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrrrrlrl part_lllllrrrlrrrrrrlrrrrlrr

theorem part_lllllrrrlrrrrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrrrrll part_lllllrrrlrrrrrrlrrrrlr

theorem part_lllllrrrlrrrrrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d63b33438e3ac734e70e71b0db1b3986cd8f1b01d99a367387339c1b366c369b39806e9d19a6e370ee1dc0ed86e1e71b0d7380359ce39d0e7463671b361b363b61b801ce3335ce366c1e8ee0371b1b8c6ce71b383738d9b00dd8db0e9d9839d186aed87879c6c37381d8db0e7400
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrlrrrrl part_lllllrrrlrrrrrrlrrrrr

theorem part_lllllrrrlrrrrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrlrrrl part_lllllrrrlrrrrrrlrrrr

theorem part_lllllrrrlrrrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrlrrl part_lllllrrrlrrrrrrlrrr

theorem part_lllllrrrlrrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrl part_lllllrrrlrrrrrrlrr

theorem part_lllllrrrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrll part_lllllrrrlrrrrrrlr

theorem part_lllllrrrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1add668f30d8dcb0e6b63634d968739d870e761c1b6669b388ec6cd8d98d66b61b636806e66c7273383b2b67101f1762762d8792e79c0f25cec6b61ce3ac0ece03d35b0dd0e9c6f2079391bc71c6cc6b639730d9cc7380ee8e9d1ad8e5ce0007a9bc9cc19cb0d756cd8d9b03b4ec6ad80e75836ccd986ecc78f0c1b01bb337847732135979b1ce1bd0d86cdc36703aecdc1e6d81e3c0e67363b360ee707a76003cb71b07e38c035d2ecc68cc0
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

theorem part_lllllrrrrll : start.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72b6a6c63a55b356a7435d4c2d0ea762adb1b1686ea19ccb8da6c69c371ad383d81d4e355ae4e2d1b435cc334e9c56b4da2d1ab51b2d98d68cd3666ce1ad6168d5ac1ad9968ea369969b4d8b46ad419e883ca7a546db1c748dccdcad1d43a2e940
  decide +kernel

theorem part_lllllrrrrlrll : start.l.l.l.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x797272e44dd72e44ec6f19e8f06bac1e4ce64d7b201eb03c3c97a65a0f2e4e5c89cb935c8ba9d2e4d996873a1d9c4d6746cc7535a3639c35cd8c35b039d5a9c06d8ce6e5a1b072e4e5c81e1e5ca4e597664d9ad4c39c756383a9b65a1b1b8c3972c0f03a5a72e40
  decide +kernel

theorem part_lllllrrrrlrlrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1f317786e83a0e9e96a44dc73878e705dca3b56a0d9aad96a1b3566ad40e707c5c9ca356a78ad86d355ad0365b89b32e66c1ab535c8d965b4b8d60398f526ab65cc8d9733983566ae7146ad3a3a669d334073072e4e5c8b6d91ea1b6d88f67106cd9b50ee06cd83b3273a3e06eb0736361e535b2743771c0e9ada706e06cd86cb4e9c6e0d5cca7338b663596839979c3c26b634d3b1a686b8b9c6c6b9c135ad1ad9c1b61ab671ad0d6ccdc0db00d9ab54733665a732d06cda8d9ad35a0366c0738b6d1b56a8635b4da19b2d5a9ad430d7296bd436d51e87836c1d36b0d74c334d5cc9ab4d5a86add1a4da3969b58cd1b41e706c03e3c0
  decide +kernel

theorem part_lllllrrrrlrlrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6bb36275a2e9d4d728dd0ea9ab591ba81b606ece5c8874d6cdc30dd503b0
  decide +kernel

theorem part_lllllrrrrlrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrrlrlrll part_lllllrrrrlrlrlr

theorem part_lllllrrrrlrlrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae5c8bbd21b66c5b323766436b46ed881b60
  decide +kernel

theorem part_lllllrrrrlrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrrlrlrl part_lllllrrrrlrlrr

theorem part_lllllrrrrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lllllrrrrlrll part_lllllrrrrlrlr

theorem part_lllllrrrrlrr : start.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d392ec78730f1d93a5ec3837a21e1e54ecec6c83e03ca9d6f0f07c1b970c3e93a40
  decide +kernel

theorem part_lllllrrrrlr : start.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrlrl part_lllllrrrrlrr

theorem part_lllllrrrrl : start.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllrrrrll part_lllllrrrrlr

theorem part_lllllrrrrrll : start.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1aaad9c6c65ce38e48d56d3a33a7448
  decide +kernel

theorem part_lllllrrrrrlrl : start.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d355b8c8d6e8e28d35b2b6946e966462d55b8cb591ad5371b61b16ccdc621cd5a1b568d9ce332e5439d04e6d5a1b686973a8d9ad6839ba09d2e4e972397235c92dad1cb91b5a39721cd68da9d211b58b6a34b96d1ae9135a72e45ab51ad296ad62d5aa36b16ad9221ad356c8db4392d6c9b6274d1b49365a96b4ba521aba664d5d2d3225b8e6d0db82d99b8c4e6b1b35a1b3985b36c39b08d9ad46cd6b06e37416cd8d8d9b473826d35a369ad0e674d0b5b1ad86cdb04395a6d8cb71c46ad68b699738d84371c56a6cda39b0cb547339c2b65369b1b4d6865b6286adc665b2359a5cad366208
  decide +kernel

theorem part_lllllrrrrrlrr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b53568d6a6cae50d9d0da9b656a1b0ba9aae56a1b87368e1371c5b326cd6ad0db0b9b51b8474cb4e5b5689ae45b93886d36d0d2d9b86e13969b8cba474ba4e665b486d3a16ce5a3a71cb90d9ad68239b51b16e389ab39d195ca8d5a5d2d2db848ea6752336ac6ace56a1cba9106b4d95ca35b2b435ab649ad65d3105cab71c5ca36c7172d26cd66b0db0b66c6e10d6b1ad36572835aad1cab4e6d46e196a1d372cb408
  decide +kernel

theorem part_lllllrrrrrlr : start.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrrlrl part_lllllrrrrrlrr

theorem part_lllllrrrrrl : start.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrrrll part_lllllrrrrrlr

theorem part_lllllrrrrrrll : start.l.l.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab652d9726ccd98e5c8d6cc6e41ad34d99d9b0eb60c73306c9b32d9b19a9cb9390d69a74ccec76618d90d356ccd58e5a86aec7866cb41a1d9723ce39c3639e183b0ecc9e71ce1e31b36071d93ce396360e035a7568d9b1d5acd60f1b5c834deb41c3671ae03a9ba6d666cc19a720d935a5a9d93d234eb4d8e986cb969b41a37961c6ecb64383c717337441ab533a5ab5d18e874b729c1a6b635c66cb5c60e6b568346af49d1069ab3ac71a6e8e1d38b4f45835a74cbac9d4668340
  decide +kernel

theorem part_lllllrrrrrrlrlllll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d9b34336c71359b3351ce1eb0ec3a60d6b49ab56e3186d4d6b30726b5a4d7334c35a5b336631b2d69b1a0e74753a80e9a6b63c4764eb4d0674d4f26d330d66d2e64272d70e6396b8723b1d89e68ec43a9d91e836c71ce33c61ae71b0ecd836d1b61ce1ba36c39e806cd6370d6c6c6d93a36874cd9b501b8b66637239d85b3346d69806ae718b56cc4e6669ad8d9a1ac6cce4d6c6cd0d8355a9ad336983a6af46644d99b316ce626b639a35b1b43635b1b361b4da1b06ccd98b5ac4d6b1ad61b1ad636c3606b64f17267a3ad0e70e71b830d56a6cccce667318036b49d1a9d36b0e97486ce4d399d31b0d68d5cb4c7135a5ad26b4d686cb5ac761a3a396cc700
  decide +kernel

theorem part_lllllrrrrrrlrllllrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x72e98dcb919adc6730e0d69ae435a74ce9c1d683a5d26b93a35c9d06cd63c8ea4db1c6d8ce1b8cdb1c1ce36670d99ce01cf2741ae4ce5e274365a9ad1b2e535c8399b4738d61b36399ac1ad9368d9a366c6e1b2e0d69c6b46d8dc36c66d00dd2e91b5a637301b3a59cb718d723b8c79038dae46b2e9371c6cc729b8cdb1c397206e06b5a718cd6ce58ec31b583a7471e89b2e64d72396d89ae41b1ae3a8e4da66c74e369706b63672c0e59b3340e5d31ba5d2335b339c70f88ecc4700e9b51ae51b8ea1ad2d9b869b8c68d99a66ba70d36e18d8366cd8dc1d3a1b399a6cd60eb0ec0d5ad26b2e5a474d35ce31c700
  decide +kernel

theorem part_lllllrrrrrrlrllllrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x794d67336435b1ec3a0dd4760ecc6bc1e4c6d6c36d8dc0ecdc1add8074e4d6c723b31b6c6c06e4f459ccd98d68ecc79072ce9ad86d8d61e3cc039c6af11d3b30d9c67363606b3636c66c9d8e39c70072bce1b8723719a79b0dc63cc6c0dd3a1b4e5b36d83e0ec435b8f43900
  decide +kernel

theorem part_lllllrrrrrrlrllllr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lllllrrrrrrlrllllrl part_lllllrrrrrrlrllllrr

theorem part_lllllrrrrrrlrllll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lllllrrrrrrlrlllll part_lllllrrrrrrlrllllr

theorem part_lllllrrrrrrlrlllrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cce63a743a749b3360dc6e1cd83671b386b4f2396e1d81ce366741b8cdb0f1d1b80e6731b1ad35a99b48d99b20d99b274e1d34e939c1cb8e58d9b06ccd4e66b8747335c3a0e674e83666c9ce1d34e9a39c06b63359cb46b35a039d31b1ce8c753b13b1d90ea743666cc6d0d9b1b0738e634d6ca66d626b65336b186b4d681d3a4d70db0d9b1b8356d87646cb6c3a1d2e9c8738d6872e9a35c3d1b0366c66d2d3a5c8d69ad00
  decide +kernel

theorem part_lllllrrrrrrlrlllrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x74ecc32e6ce1db1c1ae6c366e06b668ed8d83a6ad86b6c6d01d8f135b61d983b3275a60369b1ae7069b3635b831b2da6c335a73461d3934d6c7468ea674c1ad98b5cc4d9cc6e1738dc23667337066ce66c31b36366c3399ce180ec957c70e3718ed361c72e9b60c365b61e61b8f074ec4ed1d01ccb4e5b8668d9d19ae30d65b389d98ce472ce660d72b46e62d91ad4e6c6c5ce236b85b62036b1726d63391d8e3b1d06b634d98d396cdb0731ae6c31cc37386676331b66c6c333b31981ad35a36730d6976334c72b53a65a80
  decide +kernel

theorem part_lllllrrrrrrlrlllrrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e336b1b837835a793c8dc686ccd4d6c746cd8e80d9b2d472b94d9b866ce3072b94da66c8d716d3626b9c3373181cdcad436ac6d371c5b8c80da72e91d8d5b38e341b395a72b4395a72d1b638b94db19a0ec6cd9b8cb4035ab46ce61ad6936732d41b5368e9b5680
  decide +kernel

theorem part_lllllrrrrrrlrlllrr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lllllrrrrrrlrlllrrl part_lllllrrrrrrlrlllrrr

theorem part_lllllrrrrrrlrlllr : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lllllrrrrrrlrlllrl part_lllllrrrrrrlrlllrr

theorem part_lllllrrrrrrlrlll : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lllllrrrrrrlrllll part_lllllrrrrrrlrlllr

theorem part_lllllrrrrrrlrllrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ccdc7383637384dd874dcc1db23731db0c1d3a1b8d6b31ada71b882396d9730e1d2da98726ad693671a9b3635a0d9699b2dc635a1ad98d8e5369b61b633660399aadc60d696ccd1b33353699b21d3943a6b9698646d53a8d4d71a69cce4e71ce0d5c8d86b33969a61b668e7082
  decide +kernel

theorem part_lllllrrrrrrlrllrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b356cc36b4366366d1b51371ce866b5988d9ad1b19cd33626cd8b666b10
  decide +kernel

theorem part_lllllrrrrrrlrllrrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1da727644d7269ccb6c6d8346bb3261d331b2b66648f456d635b4e0e9b386b6c6c0d6b70d86cb66d86b603b2771b06ea06d8d371b834d9b1b8dc1a3b34d19ab6c6c30ec9a7668d1cea60e6e1b173c3709b366370cd9cc6e186e334cf1c7386365a5b36366300da66c9b363a674c1ad335a64d9b1ab53635a606b64d6c86b4d4d36c5b278cc72d09b363968e66b4366c6b4cd1b3365a0db31d986d98ecc0d9ce1cc6ce70e4731b63636c6d0e6c6c399b4d6c1b3835ce1d81ad34f31a3635b269d98d1ce00
  decide +kernel
