module

public import PeakReview.Proofs.MixZ25.Part0016

/-! Mixed root zero, proposed leaf ranks 23289950 through 23312353. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlrlrlrlllllllrrlrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38ecd8d9cc0e5d8ecc367660366c5ccd86cd98db0eb636c0366c5cb5b06ce35b0ecce63671b3806cd8b7471c3666cd85d8e36a03dcc6e076761b381b38ecdc0e5d8ec367601abb360d7366c6ce1b66c0366972d86ce36c3cce63673800d9a6b64f2361b64e398db2746d9380db36366c1e7074b5a6b60f3a06d33b1d61b363b340ecd8d9ac0d9b31ad9876c6d81cb66c6cd806b63b0dc3936d8da1e703b363b360d9b1d81d69b346b5b01b4cec75a1b363b3603b358d66b401d2d93671b3863a72d0d9cb9d136c835b316e26cd6366b43b506d2d93671b387074ae5371763b09cb9d100
  decide +kernel

theorem part_llrrrlrlrlrlllllllrrlrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f88eb63a0f66d86e0766c766c1ad8e037661f621bcce7035d9b1b361b3600f27c875b1d073c8de61db62035cc5ad89ad691cac73398b59b313b1733988da5b49ae41b2da6d136c8e5ab9989b90d96d389b646cb99cc6e84dada203666ce35c1c9d9b1d83b4c3b363b34366c760759ad1ad98072cecd8d6c1da606ccd9b0ba744d66b46b4d9b0759b340d6c5b89b36366b0ed035a9726d29cda2db1b61c365d3b08366c766c1b363b0759ccd06cd8d9b0d9b30ece6366cd806cd98b9c635a6cd1b34d9b0759b3601b33666c2d727a1366c766c1b363b07573340d6b173709b3359a2e9d100
  decide +kernel

theorem part_llrrrlrlrlrlllllllrrlrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrrrlrlrlrlllllllrrlrrl part_llrrrlrlrlrlllllllrrlrrr

theorem part_llrrrlrlrlrlllllllrrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrrrlrlrlrlllllllrrlrl part_llrrrlrlrlrlllllllrrlrr

theorem part_llrrrlrlrlrlllllllrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_llrrrlrlrlrlllllllrrll part_llrrrlrlrlrlllllllrrlr

theorem part_llrrrlrlrlrlllllllrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7ca2bcf2366e8f40d6e07d98e860f48
  decide +kernel

theorem part_llrrrlrlrlrlllllllrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_llrrrlrlrlrlllllllrrl part_llrrrlrlrlrlllllllrrr

theorem part_llrrrlrlrlrlllllllr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.r (by decide +kernel) part_llrrrlrlrlrlllllllrl part_llrrrlrlrlrlllllllrr

theorem part_llrrrlrlrlrlllllll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.l (by decide +kernel) part_llrrrlrlrlrllllllll part_llrrrlrlrlrlllllllr

theorem part_llrrrlrlrlrllllllrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x768ec336cd875b06366c6b539b1b1b06cd8db61e1adc3c076386cd8d6c9b6360d9b1ad939b1b80ec7603a5d8e2738cd8dce1d86b9c3b0399738c763b0ec760398d9b1ad939b1cd81b3636c761acec076380
  decide +kernel

theorem part_llrrrlrlrlrllllllrlrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6e65b0ee50d9b1b8d86cd8dc6c0ecb6366c36a6cd80e6cd86d5b06cd8dcc366c6ce60766c6cd86cd8d9b00dcc9e63a3ce1e701ba761869b3b18dc96e363670f31b360395b1e70f30ecd879c03b4706cd8d9b0ec6b60cda6c6e1366c6ce1d8d9b066b635a3b1b430e71b64e87638db2740e57389d8d9b0e6cd81b363b1c366c73b03b1e706ec06e64e9b361ce703666c69b3639c1d8f30f1d80371a5b27368db0cd64733a70e674e0738ce718d9c366c6ce1d8d9b06e383997389b9c361b3639c366c7383761c00
  decide +kernel

theorem part_llrrrlrlrlrllllllrlrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36730dccb60d9b1b39c1b3636c9b03b363671b0d9b1d8e3980da733b187366c1b398d9cc366c6ce60766c6b361b36359b00e71731dc6d83d8f0396ce35c1db1d806e64f3871d9b0f380731d8cec70e5738c7a70d9b0f386cd80d9d8c6e62dc6c6ce1e6366c03ae711d81b36366c3b1b360cd6c6b473684d9b1b361d8d9b0673398d9b0ec6b60c3a71b64e87336c9d036719b3631d38dc1b363670d9b1b360f1e1b0738b9c63b1b361b8366c763b06cd8d9c1d8ec37600db1b85b27635a36d0cdc6473364d9ce06cd8d366c7383670ec6cd876366c1d0d9c66cd8d1b361d8d9b0ec6cd8378c00
  decide +kernel

theorem part_llrrrlrlrlrllllllrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llrrrlrlrlrllllllrlrl part_llrrrlrlrlrllllllrlrr

theorem part_llrrrlrlrlrllllllrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.l (by decide +kernel) part_llrrrlrlrlrllllllrll part_llrrrlrlrlrllllllrlr

theorem part_llrrrlrlrlrllllllrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ba70e71738c7638db1c1ab993666cc7386dc3c06738cd8db8786d8e0e9c6738c6dc3c36e1e03436cdb1b61ce1b33639c0dd8ec336c761cc0d357331d8ec36c7606d4d66c7386cd63a701a0
  decide +kernel

theorem part_llrrrlrlrlrllllllrrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73398db361da6d072ec3b36c039c66c79c3ce0ece1e700dce339c61d5cc83b1c73b072b9c63a6cd86e81b398d73276366c39b3601b4d9c66c3738ce7180f496ae70d9b8dc0e5b1b38ec0d96a6b2d66b072d935a5b36035d8771b06b98d9b8dc06d9b0d759c0d5a9b2d9b6007b3879c1cb66c3ce06ce3a761cec0db36366c0db1b476707638d9d1b3601b33663b1c3ce1d83b3b0d9c1d9b1b3607339c7383b36366c0072e70cf31d1dc6c3b6380d798e8365b1b363b0739c61acd97389b641b4b63671d8396c738f03969a9b2e670db2035cb66c3ce0e71ce1e70366c6cd8770763b0d9d1b381b363b0ec761b8dc0373879c1cb9c3ce06cd8d8f4e8396ce3670366c761d8e371ae000
  decide +kernel

theorem part_llrrrlrlrlrllllllrrrrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b38cec63b3b0d9b0766c76072e71b383b36366c03973867670f23b8d876c7600d97272c6b64da86cb939635d3a26d906d2d9365c8d6c9b50d96c9b2e46cba7136c80ee519d8ec3cc3acd6c0d9b1d8766c0d9b31b3661d86d8db0f381b8dc335b1ad87603b1c6e361db1b60738ec3b3606cd98d9ac3b83b1d86e8dd80dc6d8761b63b0f3800
  decide +kernel

theorem part_llrrrlrlrlrllllllrrrrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce33b275c6d0769c0f93a0d6c5ce1b36366c3ce06d2d35b1ad87606d2da4d96c8d9763b0d86ae9d106ce36c3b0db1c7a740d696c6d8db0ec0d696b26d2da46cbb1c6c365d3880d7638d9c6ce0eb635b039c6e37076c6d80d9b361b366c1d69ae60763b0d6746cec06cd68d9ac3ad836c761ba39d00e5b8db076c6d81ce371b0ed8db01b366c36c3ae636c0e5b3b0d9b360366b1b361d9b81d8ec36761b3b000
  decide +kernel

theorem part_llrrrlrlrlrllllllrrrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrrrlrlrlrllllllrrrrll part_llrrrlrlrlrllllllrrrrlr

theorem part_llrrrlrlrlrllllllrrrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x763b0dce1d83b1c66ce31d8d9b0ec7603b1d8763b06b9c33b1b361d8d9b00da9b36398ec741b367619b36340dce3398795ce306cd8e761b8366c735b0dd01e666c74e3986ad9399b00
  decide +kernel

theorem part_llrrrlrlrlrllllllrrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrrrlrlrlrllllllrrrrl part_llrrrlrlrlrllllllrrrrr

theorem part_llrrrlrlrlrllllllrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_llrrrlrlrlrllllllrrrl part_llrrrlrlrlrllllllrrrr

theorem part_llrrrlrlrlrllllllrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_llrrrlrlrlrllllllrrl part_llrrrlrlrlrllllllrrr

theorem part_llrrrlrlrlrllllllr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.r (by decide +kernel) part_llrrrlrlrlrllllllrl part_llrrrlrlrlrllllllrr

theorem part_llrrrlrlrlrllllll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.l (by decide +kernel) part_llrrrlrlrlrlllllll part_llrrrlrlrlrllllllr

theorem part_llrrrlrlrlrlllllrlll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b7386e9c19ad372c369e4e830db663ccb7610da74e1ce9c1835b1b361b2d366c1cccd9b1c1d66c6b4d9a06cd8d9b0d9b1b360d6c36b359a06cd8d9b0e666b1b2d360cd9b346cd9b06ae668366c6cc6cd8d9b05acd68d69b343a06b64e6730da9e33c60d9b1b3872cd8da6c0ecd366c366c6cd80d6c6cd8732d399b06cccd9b1d075a6b1b34d9a0366c66ccc6e339c365a1ce370f0d9b1c366d1e1b361cd8cd9c06b53a1b66c36cd83671cc6cd8d9c06b36366c366672c7398e60cd69b361b4d9b06b366600
  decide +kernel

theorem part_llrrrlrlrlrlllllrllrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6bb1368d8f16cdc26ec46bc4e82dc4d9672c7393686ccf0d998e9b31ce41d23666d3345c9b363730e66c6d9c0c356cc5b336689d2d5b311cb99a738e613b483ab6685ae36709e4ee11e2eb584de21d9b1ad8336746cd86d0eb89ce367430eb585d9a6cd82793ad610746d35c89b363b0ec371c78371b866e37074d9839d86cdc1dc1b363b0ec1b38d9b0ed0e71b360e969b8ec0356cc6ae5a06ec4da3a63b279c273b11bd13a0b7136671cc7364da1cd8f0ec36670e9b31cd981d381d334dd6a26d1cc2e566c6b98ba4d725c8d84e674c5b34d5a6c2359ae45b4e36c9c35a6d1cb9d136c83872d69cb9840
  decide +kernel

theorem part_llrrrlrlrlrlllllrllrrlll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x79c6b83d3839769b60766c73603769b07671ae06cbae60e675b1b600ecc679c6e0ed8e07c8ece0ddc6e079d86b80369726a6c7339c2d6cc4eb45ad2395a1b2e71b435b2396b36689b690e719ce35b06cb99c1ad8b66c6b61b4396b35a203a7b1c33b36861e9e7061b368d9b83b0d9b1d8760d71b3a1e8738e6c1d9371e03b1d86b8d9c1e706cd8ee0ee06cec366c3ad6839e1b8dc0da5b3873a366c00
  decide +kernel

theorem part_llrrrlrlrlrlllllrllrrllr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x79339f21d9c0f235a5cb5ac1ad6368ecd8d9b01ad2f1c70d9d86ce1d9ad01cb394e671b638d5b306b8b66c6d86d01abacd9a0d766b1b580d9a5ccd7306b5a368ecd8d9b00d66b4b475ac3cce8d9c7980e671d8e359b3003a96b66c6cd83ce0e746e37079c0d6c6d1d69ad81ad6c6cd81ae366c3ad839c6cdc03b36366c1e7072dc6b60f381cbb1d8763ac0ecd8d9b035ac6d1d9b6072d6c6cd800
  decide +kernel

theorem part_llrrrlrlrlrlllllrllrrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l.l (by decide +kernel) part_llrrrlrlrlrlllllrllrrlll part_llrrrlrlrlrlllllrllrrllr

theorem part_llrrrlrlrlrlllllrllrrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e92d6ce8d9b079c1b4e8e71b83ce06d8da3b34d9b0396b8d9b035a5ccd686d8ec371ae01d9b1b60f4c396e3707a76035db1d81d9b1ad81acb59c6ce0e5b3a366c00ed9c6770c3d8e2d9c6037385e70ceb8d6c1d06f4e186cd8e6c3b3836cd8371b87706e6c0d69738e1b636c3ce072d9371b476036c71cec39d81da6d81b363b3836cd81acd98b99ad836c74738d9d80d69738e1b636c3ce00757389e6c33b186e53ce19e6c300
  decide +kernel

theorem part_llrrrlrlrlrlllllrllrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llrrrlrlrlrlllllrllrrll part_llrrrlrlrlrlllllrllrrlr

theorem part_llrrrlrlrlrlllllrllrrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x75c6c3ce0d76741db1b6035db1c1d9c6c1abad83974e8d9d803c9d71b079c1e8ed3839771b07671ae00d9ad8b9d1b439738c1b396b36689b69074ae53a71b1d8e359b341b8b9c6d0366b62d9b1b61b4396b35a2039e62ecd861f311ce366c3b0e71d8760dc6ce1e1ce370764dc6c0ec786e35c1dc1ce366c3b06cd8d9b0eb60e71b360dc6e1e1ce39b003674766d0771b41b4b96c39c6cdc072b4d6d1adc6b606e2e66b601cbad8ec0ed8db0359b1d9b06b71ae03575ac1cbb636c06d2d6d0e66d8766d006cd395a6c36c9c731ae64db236d2701ce2d8ecd866ce6c30d7389da6d833b36183719c6cb1d36639b21b363b0ec3719e0ec9b8f07936600
  decide +kernel

theorem part_llrrrlrlrlrlllllrllrrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1caf319da6d0e0f98c36c6d879c1e6c1b363b0db81b4b99c369b61b39c0d6c9b363b01d8e39d1b3b03b368366d1e70766c0d9d86ce1d66cd07638d71b3a06b4b99c369b61e7003ae713b19d8c369d8cee180e679c31dc6b83a39c6e39c1e701ccba63b3636c1c6b71b83b01ad36c3a6ce0d9b2d9c36c8371b61d86db06b4d9b072d9366c760ec9b363806d9b1d8cd986b63b19b6300
  decide +kernel

theorem part_llrrrlrlrlrlllllrllrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llrrrlrlrlrlllllrllrrrl part_llrrrlrlrlrlllllrllrrrr

theorem part_llrrrlrlrlrlllllrllrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llrrrlrlrlrlllllrllrrl part_llrrrlrlrlrlllllrllrrr

theorem part_llrrrlrlrlrlllllrllr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrrrlrlrlrlllllrllrl part_llrrrlrlrlrlllllrllrr

theorem part_llrrrlrlrlrlllllrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llrrrlrlrlrlllllrlll part_llrrrlrlrlrlllllrllr

theorem part_llrrrlrlrlrlllllrlrlll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d359b19d8c36ced0cd9b18366c672c7639c3986e370f0d9b1c3ce1b361d8e700ecb4d9b0d96c9b36036a78cf186cd9b19d8c1cb36366c36671cb1ce4da0766c6cd86cd8d9b00ecda1c6b66c3b06ce36746cec0ed35b0369b4738e706e6c0766c38db361e0eb3b0d9a6cd81d9b1b606d38d71acec0ed366c01ce6c4db2366d9383a5b26d35b0c74d9b186ce5ce89b64079c5ce23ae710e719ac6cb3961b8dc336718d9b467386e2d01ce39b0ec371b878369ad8761b706cd8f0db0396cdb0770738d9b0ec1b3635b0e71d3a0db368366d1dc1b3700dcc6c7371363720f38b479c5ce21b36359b0d66c6cb3600
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrllr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d399cc36ce3398359b1b361b33358e69b03ad8d9b0d6c6cd80d6c9b361b4e67306cd8d9c359b1b3607669b361b36366c039b8786cd8e1b368d9b0db0e6c66d81b66c3b0d9cd8760d6c6d86e36706e6c1b363b0db01b936336c9b646e41e7168f38b9c4366c6cd86cd8e59b01b3633998d96c6cb0dc6c71b3631cd8cdb0dc66c0d9d30db361d6c1b38d8d9b1b300
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llrrrlrlrlrlllllrlrlll part_llrrrlrlrlrlllllrlrllr

theorem part_llrrrlrlrlrlllllrlrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7724f68e3397620ed18
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrrrlrlrlrlllllrlrll part_llrrrlrlrlrlllllrlrlr

theorem part_llrrrlrlrlrlllllrlrrllll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1da4eccd9a1375a88de2743acda689d99ce1b367031da4ecd3667304793ab9984de882d726b984d6a5ce26b6366c3b81cb64da6b61e06cdb174ec3872e7106b4eb0d9b1d83ad60d9b1ad61d3a3b1d80d6c5ce26cd8d9b0eb680d6cc5b4f09acec3669d60eb5074b7135a5ce206b58ea0
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrlllr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d98cee31ae43cb9c2766731b35b030ec5d689ceb998437a1b33a67381ad993b631da81cb743ac9e67220da3c674e1d8cd9d07435ad86d1d9a6b3981b336761acec06b3b0d99d83ae60d9b1b61ce8e9d806cd2d9c35ad86b61d66cd035a5e389b3b0d69d83b501aecd8d9c35b3603b34eb0d9b1b3980d9b31ad87671ad3681b4cd9d86b4ec03575cc1d2ecce6366b601b362e6743666cd86b61d99ace6006cce959b0e666d938e40
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrlll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrrrlrlrlrlllllrlrrllll part_llrrrlrlrlrlllllrlrrlllr

theorem part_llrrrlrlrlrlllllrlrrllrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b662e9c70d9b1b358766d03696e26ce366c3b40e95ca6cda2db1b61b4365d3b083666c5d8e35a1b35a36cc3ad8dac06b62e71c366c6cd68759b406b662e4d725c8dcc7874758e359ccd07362db1d86d00d5b31ab99a0f1e1b8d9b079c1ce366e0ec1b36366c3ada0e71b368366d1da1ce39b01d2d9b1b360f3a0e746e35c1e6c0d9ac6b5a1db1b6072d6c6cd81ad8d9b0ecd839c6cd6c01b36c9c372366b64da1b372700
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrllrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad8e8ecce63671ce0396b4eb0d9b1d9a0366c76686cce8799d381ad6368ec761d8ec035a5ada1ad8e8ecd3667301ad62f19c3669d61ad8ec1d6cc03b69b386d81d9b1d9a1b3367301ace8ece8d9d039763ac366c766c01bace9a0f66c6ce1ad80d9a5adc86b8d6c3b3393671ce003669e2e935c8d86e4e3935b26d1b9380eb6366c1e7072d9ad0f381cb59d86b4eb03b36366c0d6c6d1ce39d81adb1b3601db1b0e36d35a1e703b363b34366c6ce60766b1ad981b4cd99d86cd3ad03b36366b0072e4d9b3618e6cd88d9adc4f20d6cc5b26cd8d9b0f41d2e4d71b36186acd974ec26b7100
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrllr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llrrrlrlrlrlllllrlrrllrl part_llrrrlrlrlrlllllrlrrllrr

theorem part_llrrrlrlrlrlllllrlrrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llrrrlrlrlrlllllrlrrlll part_llrrrlrlrlrlllllrlrrllr

theorem part_llrrrlrlrlrlllllrlrrlrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x793ab6684dda23a63ab989d6731adb031da4eb366846eb5137882da6b984d9d86cec19b4d6c3b06d9366d1e06d936746cec18f27641acec35a743b50d9b1b61ce3a740d697389ad8d9b0ee035a5cc9b3b0d6743b41cb64d9d1b3b0606b53a0e99a6ed1368e616e274e6c639b2366d938396c9b368f07939b186ce5ce26d9030
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrlrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b662e71366c6cd875b40e96c9ad8d9b0ed03566e2db1d874365ce883669d86cce1d5b306b6368ec761d8ec06b62e718d9b1b361d9b406b662f1935a761ad3875ac0da5b89ad4b9c40d6cc6b960e71b368770738d9b0ec1ad8d9b0ee0e71cd8366c786e3701adb1b360f3839c6cd8770366c6d1d3a3b1d81b69ad81b4d6c3ad839c6cd806b69c37239b3626c6cf2700eb616e3709e4d9b11ae6731378875a6b60cd9b1b361d0ee26e35c383ad45d38ec7609e4eb610746d3689b8dc3b0d99c366e19b361cd9839c6cd8761ce39b0ec1b4d9b0f0e71b60d9b866cd80d6cc6b580
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrrrlrlrlrlllllrlrrlrl part_llrrrlrlrlrlllllrlrrlrr

theorem part_llrrrlrlrlrlllllrlrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrrrlrlrlrlllllrlrrll part_llrrrlrlrlrlllllrlrrlr

theorem part_llrrrlrlrlrlllllrlrrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1f262ed31d9b1b607a61e761ce1ad35c7606e38e71ce01e4cf2e761b0d9c03b989c3cf48e6e870ec1fa4c47dc707671ac1abcce7035d8ec39d601bb383dc780d975c86b38ecd35a730073c8f71e075b1c6b037471bccd83d9b61e003e70ceb4d6c1e60eb4e358769c1cba761b33b03b36366c03b3867698ecce8d703b4d800
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7d9875c6c1cbce3740f4ec359d01bb0f71c0d7686ce3b339c8073c8f71875c6b037471bb30f71c00f98ced36870eb8db076706b6746cec0eb636c03cc67a4ece3583b4e00f25dd0f307c91acb5b4369c75a6b6036973386cec366c3ad60395a9b339c6b58365ad8db0e03667669ce607b1d86b4ec06b4b5b90db1b1d9a6b601acd6968ed47671b33981b339c6b5801adad8d9b079c1ce371b83b81b6363b4db036d35b0369ad875b0738d9b01d9b1b60e8d6cda1e7039763b0d6760766c6cd81b6368ecda0d6d35b000
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x793ad8da0f23ce370d98d66e3b0738dc03c979738d86cc0f8a63d25adb1b360f3839c6e37079c0db1c769ad81ada6d81b4b99b439c6cdc03b36368746b71b43ce06b9d86ce0ecd8db0369c766c1ada6b6007738cec61ec65ce300
  decide +kernel

theorem part_llrrrlrlrlrlllllrlrrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llrrrlrlrlrlllllrlrrrrl part_llrrrlrlrlrlllllrlrrrrr

theorem part_llrrrlrlrlrlllllrlrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llrrrlrlrlrlllllrlrrrl part_llrrrlrlrlrlllllrlrrrr

theorem part_llrrrlrlrlrlllllrlrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrrrlrlrlrlllllrlrrl part_llrrrlrlrlrlllllrlrrr

theorem part_llrrrlrlrlrlllllrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrrrlrlrlrlllllrlrl part_llrrrlrlrlrlllllrlrr

theorem part_llrrrlrlrlrlllllrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrrrlrlrlrlllllrll part_llrrrlrlrlrlllllrlr

theorem part_llrrrlrlrlrlllllrrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x766cd87366c19b4e366cd831d68ed0d66c6cd36703d3b03ad1d686cd359cc1d9b601b5b0eb60cd9b361b366c18d9b1ad93661b3635a9b8d81d8ec1d68ed435a731b3636703d8ec00
  decide +kernel

theorem part_llrrrlrlrlrlllllrrlrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366678c366c6b63c366703731c6ce3720ead1da86cd8d9b0d9b1b360366c73361b36399b06d3a1b4d9b0dad83671b1b3636700d9727346b931ce3364e9c8ec5b26d90746b4e5a86cd8d9b0d9b1b8cd983999b363a06ccd8e69b1b0b64d9b1b361b36366c1ad80d9b1d8e8d67072b63b19cc1b363730d9b1b9c078e366c6b361b36366c06cd8e99b0d9b1ccd8369d1b636836cb476a1b36366c366c6cd8079c36c3b1b360ec9cd8f074ec0e6761d87636c1ad9366c7703b272e700d6cc6ae66836731b638dc61ce2e636e1c6d8e06cd8dcc39b1b1b3603a5b27346b93a1b2d4e6a3b16e26f107472d4e66a1b36366730e66c6d8ce660e99b363a00
  decide +kernel

theorem part_llrrrlrlrlrlllllrrlrr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1dc938dce1d5b063ae711d1ccf18d9b19e70e0e719d31adc3366c701e61b5cc3ae710ec66e31e70e3987633b18dc761d879c3c03d5a3b94037724e1cae718ecd8d9b0e7072b5c6e1ce80dca79c33b361e60363b19e631cae718f386cd879c366c06ce98dcc9b8dc39c3ce1b3601e380
  decide +kernel

theorem part_llrrrlrlrlrlllllrrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrrrlrlrlrlllllrrlrl part_llrrrlrlrlrlllllrrlrr

theorem part_llrrrlrlrlrlllllrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrrrlrlrlrlllllrrll part_llrrrlrlrlrlllllrrlr

theorem part_llrrrlrlrlrlllllrrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7b1d85b5a3ad0c6cd8f19b8c366c76336c60e6366c6d3586cd8da9b3341d8ec074e3b476139c66c7638db18738b9c63b1c6d8e066cd8db19b30d9b1b638db1c0e700
  decide +kernel

theorem part_llrrrlrlrlrlllllrrrrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b53b19d8c373b0cd9b183b1c731d8f30e7606ce398ec6cd8763b00f38cd8db19b8c399738c7638ec700e716c7638da706b993b19cc1b8d8dd1b0d9b1bb0d81cb66c6cce61b3636674c039c6e361d9c1ce39c37381ad2d9a6cd9c0da71b8d6c0e5cd3686cd8d9b806d9c3ce0e673879c0d5b3670d6ce072d9b1b3606cb69b6c0db1c6e370073ce0dd835b9383a9e741cec1b36b627901ae713cd867630da9b38d9b360cf36183ce87876361dc3b83b1d81ce39c36c3ce1b60ecd61b8dc1dc3ce00738e34ecd86c8e71ce16d89d93710d9b1d879c3c1b8dc2d9b44f389b38835b30db271ad93686d938d7389b640e7619cc6d8cdb187638b9c636e19b6381e33639c6c3b1b1d8c763b0e7800
  decide +kernel
