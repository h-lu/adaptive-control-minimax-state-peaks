module

public import PeakReview.Proofs.MixZ22.Part0020

/-! Mixed root zero, proposed leaf ranks 20628994 through 20651272. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrlrlrlrlrlll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cce70e6730dad1b5a1b360d9b1ad0dac6d1b4da1b58d8d9c1b366c366cd60d9b1b607339c366c0ea751ad4d69a6b6390753b4366cc6cd8d9ac06cd9ab50dc6cd6a06cd8db06ae93699b8d88d5749ad8e66c439d1d3728359ab1b334e36669d06b3563599c6cccd81ad35b0d69acd580e67386cd80e719b31b639b0d9c1b36366c1b368d9c3671ce0da6cd61b4d6cc1b636c0d9c6ce1cce701cda39cd0da6c399cd6b06d360d9b1b360dcc6d691d386d36cc8da706b3598d666b36360d6b1acd660d69acd61b4d6b01d38e9d0e67300
  decide +kernel

theorem part_llrlrrlrlrlrlrllrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b66c3d0d9ac6b4d6c0d9e839e1b4d99b36074db03569ad991ab5356cd88738e9d035a6da706e666b41d99b0e1bc8db643c75a073636358d9b1ce1b30d9b1b361b346e370d9b0e66c0e6699b3398d86cce636366c6cd86b40d66ccc6b363635b1b1ac1acd66366673363406b964d9c5cb2356cce49b362d99c90da6d1ad35a03a6d31e869cd69b0d69cc367a072d9c4db30d66b4d89b59b03a71d3a06b5369d1cc7339c0eae5835a6b1ad35a1ad35a35a6b40d69b1ccd399b0d6cc1b356cc6d035b398d91b59b2d06b3635a6b435a6b1b2d35a06d9a6cb60f4366c6cd86cd8d69b00d996b273366c46cd8b66724da6c6cd886d36a35a6b6500
  decide +kernel

theorem part_llrlrrlrlrlrlrllrrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad6366c35b31b26cd8d9b03a6d1acd5a366c0e9c6b36635b06d3a7036cd89d9ac1b36366b0d69ac6b4e6681b358e9738d836c6b58d9b00d5b389b51ab66c4dcc873a36a740d731b386b6366c7360da6c1b5399763986cd81ad63999d8e61b4d83ab9681b362d9c738d8723569ad1e38e70e43696e66c3661d365cd1a06ccd8e5c8d9b0d99b1cb986cd8365b1b33646cd86ccd8d99b30d9b0366c6cd86cd86cd8d9b0d9b06cd366c368d9b1b361ad80d999b46cd335a1b34dc38d96c366c73871b33981ae36358e5b1ad1b30d6c6b46b61b2d8e5a366c01b38b64d7388d9b172c9ab66c4369b51ad37280
  decide +kernel

theorem part_llrlrrlrlrlrlrllrrr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4db48e9da0da7546ce0d6b1b334d9b1b06b58d669ccd8d81ad366b0d9ad603a6d46d35b321cce70399acd98e46ad8d3738d86cc1b64e9b6383768da6c06b698d95b9235b1ba681b3334e6668e71b1b26e361ce36398d9b035c6c69ad8da391b3370e5c8e71b0d99b61cb98738dc0359ac6cccd9961ab5365b1b334e406b53568d69b32d4369c6d3680
  decide +kernel

theorem part_llrlrrlrlrlrlrllrr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrlrlrlrlrllrrl part_llrlrrlrlrlrlrllrrr

theorem part_llrlrrlrlrlrlrllr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrlrlrlrlrllrl part_llrlrrlrlrlrlrllrr

theorem part_llrlrrlrlrlrlrll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrlrlrlrlrlll part_llrlrrlrlrlrlrllr

theorem part_llrlrrlrlrlrlrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cb9c6c366c6e0dad1cd9a1b4e686cdad0d6d81ce39d0d9b03b19a6d3c391b363a6c39b358398d6cd89b90e7346b6366c1b1b38dad0d80d99b346b4dad236a74366c6738c1d36a71c9b64e8e60371b1ce1a6b70db0d71b8366c1ce339c365b30dc6da1b3670736366c1b363606d364e6c71cc6cd8356cc738ce6c6c3669b00
  decide +kernel

theorem part_llrlrrlrlrlrlrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrlrlrlrlrll part_llrlrrlrlrlrlrlr

theorem part_llrlrrlrlrlrlrrll : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ed9b071e8c36ec370e70dd1b86c0ec9d1d38766b618f23b2741b6636cc36cc76435b636386e71b06b9c63b8c0366c6c6cad94d5a86d3367386cd80eb1ace4e66c74d0d6749b8ce63c9a06cd8d8d95b326ad435b1a738e70d9b00
  decide +kernel

theorem part_llrlrrlrlrlrlrrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ced9b0ecd07a1ecd1d683c0dbb0d99b0dc7a0dd86b86e380dc6e1b1b8c79c63661d8ec3a760d8e7618eb635b0d873a306e35a8db0d9b51b5a0d9cce1b36360e761accd66c1b61b8d69b390dad06cdb1b61b0dc6e1b00e71b386cd87638d8bb38746c6399974ce21cce6366c36a6d1ad536a1d38da6c036b35a1b3358d9b474e875b0e6d06e3639836666b1b68e9b660f27660d99b361b3359b06d98d6cc0d9b1b1ba3601b38e70e6730ecd1d86c6758e8d8d1d338ba66c439c7386cd86d535a35a9ad50da6d1b4da00
  decide +kernel

theorem part_llrlrrlrlrlrlrrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrlrlrlrlrrll part_llrlrrlrlrlrlrrlr

theorem part_llrlrrlrlrlrlrrr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d35b1b0e5a6cd1ce39c366c0e6c71cc6b8d8738e399c36c6d86cc399cc6cd80dace1ce6731b360739b1c366731b3635b00d9a6b358d986b3534e666cc73346b4d81b6cc35a74d980
  decide +kernel

theorem part_llrlrrlrlrlrlrr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrlrlrlrlrrl part_llrlrrlrlrlrlrrr

theorem part_llrlrrlrlrlrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrlrlrlrlrl part_llrlrrlrlrlrlrr

theorem part_llrlrrlrlrlrl : start.l.l.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrlrlrlrll part_llrlrrlrlrlrlr

theorem part_llrlrrlrlrlrrlll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4db0d96d83698e6c6b61a359ab46b4d686b58b5a6ad41ae4da1b4d6b0d96b583982d9ad1b35a1b4b6c1ae4e1b4db0d96d8369c1ad365a8d69b2d90d66b45ad365a8356c9b4359ad1ad35a1ad62d69ad06b938139726d16b93626d62d6b1365b6239365b49cb64685b4d8d68d366c6b46359ab51b35a1b62db11ae4e1ad68d9ad0da5b48da608db270
  decide +kernel

theorem part_llrlrrlrlrlrrllr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b35a366b436c5b35a0d69c366b46cd686d8b66b41ad38356a6ad46b4d6a1ad35a3356a6ad41ad93686ad356a35a6cb50d66b45ab4d5a835b26d038d9ad1b35a1b62d9b06b9361b35a366b436c5b360d726c1ad365b235a6b435a6b466b4d96c835b26b435a6cb646b4e5b21ad35a2d69b2d906cb64d681c365b272e466cb935c89ad35a2d66b4636b16d68c366366b45b35a26d2dac46c871b6363968e4db1b1cb47235a6ad46cd686d68cdb186b4e1ad356a366b436b45b6235c9c0da0d6a70
  decide +kernel

theorem part_llrlrrlrlrlrrll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrlrlrlrrlll part_llrlrrlrlrlrrllr

theorem part_llrlrrlrlrlrrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cccb59936c6c6cd8696cd8e70d23595aca6ce39c392d9c738724356a738cae6651ab536656cca0d6c9c355a9ce39c32d9c51b2b54d9c738725ce370c86ad4d956a8d69b32b65074e0
  decide +kernel

theorem part_llrlrrlrlrlrrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrlrlrlrrll part_llrlrrlrlrlrrlr

theorem part_llrlrrlrlrlrrrlll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d4e369c36a746d4e0d9b1cd86cd8e703670d996cd8e26b9472b66c6635a86ccb9c6935b323656cd8d89ad9906cd8d9b30d9b1b3606d360e66b3997321ce35a6ccb67107336c399b606ce1ad4d8da9d0d6a6d1b538359cb46b4d99b306cd68d9ad03670369c7386d38e706d8db0d9b06b6361ab6998da8d6cb1b4356b4c9b51ad96368366b46cd686cd8d9b0366c6d0738d5a9b38b66c60e746ad4d9b19b36340e66da1b36b5035b1b0da6b946d396cc86d38da706b4d699acc366b1b2d3366698366b46cd681b363680
  decide +kernel

theorem part_llrlrrlrlrlrrrllrll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ccd8b9c6e18e9b34d6c30d9b1b386cd8d9c1b358d9b0d9ac6cd80e5cd398e46d66ad06b4d68d69ad0d69ab46b4d5a035b326ad9c46cd8d366c72366c6cc6cd8d981ab67137336235a726b63646cd8d98d9b1b380369d1ae53686ce7039c6e16ccdc6c31b2d935b2366d873618738e70e4d9b1b3639c1b30d5a6cb51d8e8f1d836701b32da4d69b1b8d88d9b172d989ad935a39e1b8606cd8cd6366c66c366c71ccd1b3638d60d9b1c73346cd8e3968734dc38d9c730d9b1c6ce3603666672cc6cd8d8d8d9b19b06ccce36666c371b1b1cb46cd8d8e5a01b4e3569ad0d9ce80
  decide +kernel

theorem part_llrlrrlrlrlrrrllrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ae4d99b388d5c9ad8d9b10da7474ea0d66b1b338d99c1b33598e66c71ccd8e81ad366c35a6cd6039c7386cd8356ccc6ccb691d2d9c98d9b172d9c306ad998d6a35b2c6ae41ab358d9b19b46ce3360d966ac6cd8cd72366c66b40d9a6acd61b363566ac073369b4367380
  decide +kernel

theorem part_llrlrrlrlrlrrrllrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrlrlrlrrrllrll part_llrlrrlrlrlrrrllrlr

theorem part_llrlrrlrlrlrrrllrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d4da35a72e50da9c6d38366c6b33661acd63599acc1b35a366b60366c6b60d5b331ad46ad998d5b21ab66c64d6a359b4cc6b506cd3599ac359b1b3333958366cd1b3359b01b3636c0e56ce2738d9c46cd8d366c6366c6c6cd8d06ce2dc6c4d9b1b4d88d9b1b31b363986cd63670d9b1b3806d36a366c5ccc6cd8cd9b183729ae51b363366c68d9b1a6d363406ce635b06ccb935a6c6cd88d9b16e49ad35a39c6e10d6a6b51ab53666cc839999ab1cccce6661b36336367198d9b1c6c6cd8cd81b334d666cc3599b31b38d8ce6660366c6d80
  decide +kernel

theorem part_llrlrrlrlrlrrrllr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrlrlrlrrrllrl part_llrlrrlrlrlrrrllrr

theorem part_llrlrrlrlrlrrrll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrlrlrlrrrlll part_llrlrrlrlrlrrrllr

theorem part_llrlrrlrlrlrrrlrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d399b1ccd87336399b06cc39d17368c6cb646e395c371b2ba0e71cd83660d9b873869b36366e0d9c6b83670735b2339b618d96c8dc6ccba86e3596b41cd8e6c1b380
  decide +kernel

theorem part_llrlrrlrlrlrrrlrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce8e6d0dc735a0d9b86cdc0e6c6c39e46ad4d9b19b36341d3b235a6b4d35b1c81ccd9ab50e66cd5a81b36368366c72c6cd8d9ac1a6cd8d8d9b360d86cb8d6d360cd99c6b366c1a1b4cd98d996d8c366c66b4da3660d66c6c6ce2d9ac1ad8d359ad1b3603a6d46cd8b65a86d36c8d9b19b3366036731ad80dc6e1b361b36366c1b36361d4ecc3666cc6b36359ac0e9e1ad6366c6cd80d9b35a86ce6b40d9b1b36072d9b137236c9d83671b366c1b1b58dc34369b1ad2d9b076635b1b341d35b1b0d6c6d3581ad35b3435b19ace35839b5874da6c0738da70d9b00
  decide +kernel

theorem part_llrlrrlrlrlrrrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrlrlrlrrrlrl part_llrlrrlrlrlrrrlrr

theorem part_llrlrrlrlrlrrrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrlrlrlrrrll part_llrlrrlrlrlrrrlr

theorem part_llrlrrlrlrlrrrrlll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e370e371c3b361b359b0f306db361d9b01d9b0db31d0db66680eb471c75a38e1b4e6738366c6ccd839b5a1ad368366cd86cd8d9a61b6c35a6c035ce31b9c61ad936c872d69ad18dad8d6c30d6ce31b9c41ce33998d97330e719b31cb660d9b19b3631b335b1b61c1b63633998d99ce300da66ab54d5a86ccd9b1b40
  decide +kernel

theorem part_llrlrrlrlrlrrrrllr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ce6366c6ccc36d1ad360d726cd8d91b35a683b1ce36371b0dc6b1ae3581cc735a6cd86b4d9b80db1c1b66c6b3586cd8d66c0e63ad366c35a6cd81d8e0366cd61d86d9b0ec1ad66b0ec36cd87606cd8d8cda6d1b3618d9ac6cd8d88d999ad358d6c346cd8d9b1b183671b16cd8d9c26b4d68e71b11b34b59b1b3618d9b1b3636300d9b1b3619b31b36339986b635b0cd98d9b16cc1b3663366366c66cd8c366cc66cc6cd8ce6606cd8db0cd98d9b19b30d9b1b619ac6d8d8cd983666cc66cc738e63366c61b33663366366c6cd866cc03666ad4d6a1ad9c0
  decide +kernel

theorem part_llrlrrlrlrlrrrrll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrlrlrlrrrrlll part_llrlrrlrlrlrrrrllr

theorem part_llrlrrlrlrlrrrrlrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1bb0dc39c3761b86d836cd686b635a6b436cd81b66cd86d9b01b66c39c6b3586d9c0db366c36cd803ad1c7631d68e3a1b3666c366c6ccc39b61b4d8371b335b06cd8d99b0736c35a6c035b36366c361b6c6d86c1adb1b618db4da306b66c6cd86c36cd8d9b0d835b36366c386d9b1b361b01b5a3636c71b0e9d1b1d38d8399c74e361b3399b0366c6c6cd8d9b0d874e8d8d9b1b361b06cd8e366c6cd86c3666cd8d6c3600d9cc6cd86ccb99b13665b321b36368d9b4e1b3980
  decide +kernel

theorem part_llrlrrlrlrlrrrrlrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d366c366c6ccd0e6d86cd8d8366cd1b3636661cdb0d9b1b6036cd875a6b41ce39c39c738366c6ce701b6386d9b0d69b361ad366c0d9ad3686e701b666cd839c738738dc1ce370dc6e03670ec6b4d9b0d69b3606ce9c3b00e6cd8786d9b0e1b366c3b0db361e06cccd9b1b1a366c6ccc36671b36363706cd8d99c0d6c719ad368db0c6cd8d6c7186ccd8d9ac6c6c366c6d3340366c66b36386cd8cd9b1b361b06cd8d9b0e366c6366c66b6368c1b363366c6366c66ccd98c367319ad31b363366c606cd8d8d9c6c366c6c6d8e360d9c6e1c73386cd8e3a71b0366c71b3631b3638d99b346c1cce63366366c66cd8e00d6c6d1ab59356a86d38d6c6d80
  decide +kernel

theorem part_llrlrrlrlrlrrrrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrlrlrlrrrrlrl part_llrlrrlrlrlrrrrlrr

theorem part_llrlrrlrlrlrrrrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrlrlrlrrrrll part_llrlrrlrlrlrrrrlr

theorem part_llrlrrlrlrlrrrrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4e39c369c738366c6cd835a6c35b331b51b63686b64da8da6d06cd8d9b0d9b1b3606cd8da0e66d86cdb0733636706d361b4e369c369c6d3836c6d686cd8366c6d0399c733873361ad361b363670d9b1ce0d9b1b360d9cc6cd81ad8db0d71ae0d69b0e71ce1ce3986da36c366c1b398d9b00da71ce1ce3986cd8d986c6b64da8da6d0d69b51b4da0d9b1cd86e360d9873363663666cc34da9c6d386d38da706e36366c1b307333998d68d4d9b1ce1b3636c1b363661b30d66b1acd61b1ce398e71cc366c6cd836700
  decide +kernel

theorem part_llrlrrlrlrlrrrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrlrlrlrrrrl part_llrlrrlrlrlrrrrr

theorem part_llrlrrlrlrlrrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrlrlrlrrrl part_llrlrrlrlrlrrrr

theorem part_llrlrrlrlrlrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrlrlrlrrl part_llrlrrlrlrlrrr

theorem part_llrlrrlrlrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrlrlrlrl part_llrlrrlrlrlrr

theorem part_llrlrrlrlrl : start.l.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrlrlrll part_llrlrrlrlrlr

theorem part_llrlrrlrlrrlll : start.l.l.r.l.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb664dd1cce6b419e3b35a0dac6d6838365ce326b4e5b0d9b2e60d9789b8d8f1c1b3666cc0e6c3ad3666cc1d5a9b334d9c681b5a36b41b8d80
  decide +kernel

theorem part_llrlrrlrlrrllrllll : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d6c36c6d1b63686d8d8db1b039c738e70e673036b4d686d69ad07366c4e9b3621ad4d6a39c6b1ccd680
  decide +kernel

theorem part_llrlrrlrlrrllrlllrl : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b8b9c4d9b86b59a1cd8db073635b4399cd0369ad35a3a7435a6b474d680e717389b4e36c6d83696cc6b4d369839c74e1b36c70369b61ab64d666b4c1b36371b3806d35a6b46b4d686b4d68d69ad00e71b86e1ce8d6e0d7306d38e636a71d381b336635a6d1b1ad368da701d3a369b660e70ec7986e636d381ce39d036666b4b661ad9986b365b0dac1acb665b2365ac8d96cb46b640d99b38d86b4d68d69b435a6b46b4d6803ad8cd6c61d96c875b1ae61b1ad8d9b0d83b336606d399a7339836ccd9b035c9ad8da36c70d6c6d46d8d81cd9b1d3a3600
  decide +kernel

theorem part_llrlrrlrlrrllrlllrr : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x74d9ce1b661cd8dc1b39c35b3839b1b60374e8d8d69ad1b03b89d68f0db361d8366c6cdb0dc0e71d8e1b3b1c0db31d86d9b0ec1b33635a6ce1cd81ce3b1c399d8e01cd69ad1b1ad35a35a74035cc66e363874ce6369c7306cce636c6d86d36360738e743639c73a1ce0d66ccd86b586b58da1cb3699b0d72c356ce1b580d99b31ad368db0d69ad1d300ed8cd6c61cb91d9ae61c6d8d730d837176306e5a733436c6d86d8d839b636369c36c6d1b4e06d8db0db1b00
  decide +kernel

theorem part_llrlrrlrlrrllrlllr : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrrlrlrrllrlllrl part_llrlrrlrlrrllrlllrr

theorem part_llrlrrlrlrrllrlll : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrrlrlrrllrllll part_llrlrrlrlrrllrlllr

theorem part_llrlrrlrlrrllrllr : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x79c4
  decide +kernel

theorem part_llrlrrlrlrrllrll : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrlrlrrllrlll part_llrlrrlrlrrllrllr

theorem part_llrlrrlrlrrllrlr : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e71399e31d99b3074e6731b38e60db36366c073366366c6b0da71b4e1b2e6371b86cd806d68eb46b90ecd8d86b4db1b86ce01e33c639b36366c0d6c9b4e398e66d07369c6c74d8d80d666b346cd3668734e8da69b435b31ccd8d9c6c0375a1d68eb907366c399cc6d66cc01cce6399cc36c6d86d8db06d8db0db1b603673398e71ce03b26d691b4d9a6369b36307368e66c738d600
  decide +kernel

theorem part_llrlrrlrlrrllrl : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l (by decide +kernel) part_llrlrrlrlrrllrll part_llrlrrlrlrrllrlr

theorem part_llrlrrlrlrrllrr : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7b1e669ce341e563b3638dc70d96d301d8ec1b6c69b8c36ce34db19b303b1e073639b50cdd473b06c0f7199cc3ce3b1da0d6c3663a75a1b361b8c0f38cce61eb4766c1d68ecd81b39c1cec31d9b0ecd8366c39d860369ad61b4d6b03ad1d686e0ee366c366366cd8707a7661b361ce8d86e366c3c074eb350d69d66a075a3ad0d9b00
  decide +kernel

theorem part_llrlrrlrlrrllr : start.l.l.r.l.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrlrlrrllrl part_llrlrrlrlrrllrr

theorem part_llrlrrlrlrrll : start.l.l.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrlrlrrlll part_llrlrrlrlrrllr

theorem part_llrlrrlrlrrlrl : start.l.l.r.l.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1dd13789cd78c3699b62db18e9b363030
  decide +kernel

theorem part_llrlrrlrlrrlrrlll : start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b678c6cd86b936c1b3b1c366b0d731b6036c6c6d8d837638ed1c3719b6383b19d8c733b183ad871d9b0e1b638e6b61c1d8ceb470e6763806d3636c6c0e5b631ada3665d30d746da0db1b46d3681ab4d9b19b3630d9b1b36366c0d69b33661b356a06cb669b0d69b31b66635b3306d39b0db346b5a7206b39b1c366b4366cc6d36a0359b38cd91b3366c6cd81b365a8d9ab4036731b1db0d86ccd98738e74363b4db21b83666cc1b8e398db1b3839b1ad35b06c6cd9a366c0e761b6637907368eb1d9b01b3726b8371ce06cd8e66c6cd8367360d9ab51b35a00
  decide +kernel

theorem part_llrlrrlrlrrlrrllr : start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x73a3a6d9839b1bb039b663686e8dd0366b635a1b361b35a35b3603a7646d8db073398db1cd81b3666d31b33660e9d1d3a06b6636c35ac6d80db67071b8e1b38dc9d60de47073370d9b8356b61b335b03a746e83669c6cd31ce358da399ac6d06b6366c365b1b335806dc6c366d9836d361ce71b80ecd86d9b0766c36cd8e700d9ce70736635a6c6e41b670db436cd86e71b00d9b1b361ccd6c366b81b4da35b1ad81b3335366b1c6cd8c366c6b46ce358d99b00366c67366e0d86cd3a746cd3838e761b8e1b607a32dba1b741e30f46b635cc1ce7641ce1bb30dcd60d6c6b61b2d6c3666b603c6b4e86de400
  decide +kernel

theorem part_llrlrrlrlrrlrrll : start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrlrlrrlrrlll part_llrlrrlrlrrlrrllr

theorem part_llrlrrlrlrrlrrlr : start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad4dc5b36360d9c731b4e70738e9ad0d8d9b46dc0356e36361cb399a3a747a1a6cd639c6cd38371ba00e6b986ec83ad399a1b63636c706da71b386d8d8d9c0db1b1b636074d9a367361cf06cd9b0d9b036c9ce39c399b06b4d99ad3839b1ad35b035a6b3586cd9b0074d68db1731cb660d96d8d86b639e19b363600
  decide +kernel

theorem part_llrlrrlrlrrlrrl : start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrlrlrrlrrll part_llrlrrlrlrrlrrlr

theorem part_llrlrrlrlrrlrrr : start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8e9731cb646ce638ed86c365b3036d0f2e46765b23876719b38c35a3b4db0d8da7361b06b41ad8366c73a39d0d8ed35b30738359b30e7473c86c75b31ad9839c1ad906cb4d968765b238ecb6470eb9399da3835a35c9ce3ad1c1ad06b64797275a38eb4706b91cb93ad1c75a3839720d6c8366c0
  decide +kernel

theorem part_llrlrrlrlrrlrr : start.l.l.r.l.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrlrlrrlrrl part_llrlrrlrlrrlrrr

theorem part_llrlrrlrlrrlr : start.l.l.r.l.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrlrlrrlrl part_llrlrrlrlrrlrr

theorem part_llrlrrlrlrrl : start.l.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrlrlrrll part_llrlrrlrlrrlr

theorem part_llrlrrlrlrrr : start.l.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cdcf9ec1c73d8386ec8f0db5a61b803760e775a1bad06e61bcb47683c07837a6798c35a1e1bb9b0e378d68707a33e4703cc03b43677759a1b66c1b86dac3b01b766c31e1bb361c3c06ec1b365b89b66c38e98e974c0eb01e0
  decide +kernel

theorem part_llrlrrlrlrr : start.l.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrlrlrrl part_llrlrrlrlrrr

theorem part_llrlrrlrlr : start.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrlrlrl part_llrlrrlrlrr

theorem part_llrlrrlrl : start.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrlrll part_llrlrrlrlr

theorem part_llrlrrlrrllll : start.l.l.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1acd8e9365b26ae661359ad8e334d4753556cc8dab41b54da36687278e26cd6a3a98e69cd686c33a90d5b29c9d993b323aa754364d98dc73a87313a675386a67a8e20
  decide +kernel

theorem part_llrlrrlrrlllrl : start.l.l.r.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d668f30b3635732c6d3665cc86b4d6d04d5b1a9e8e84ecd8ec78366c361da6c6b446d9b1ab3561d3a35a6b41acd5a8dc6cd81cd8dc0dacd58e66b4d0d6ac6cd98341e716c9a3d36c3a9b50ed1d5b20d9ce1b836c6c0ecb5279b46c75a8ec1ce363a706c076698db4da366c366c360f326e66ce1ad860ecd8e4d1e66c6c9a0739398738b4e71732367386cd85b68db09b39c35b0cd9ae1cd843566d1cae64e56d8f082764cdb68dc26c3b2796c72d11d3b20e7991b1d5ad348ed40d8daaf1c51d5aa10
  decide +kernel
