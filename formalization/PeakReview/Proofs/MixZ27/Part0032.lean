module

public import PeakReview.Proofs.MixZ27.Part0031

/-! Mixed root zero, proposed leaf ranks 25456090 through 25478560. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrrlllrrrl : start.l.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x771b1939c713d93a8eccc7660ec9d91d9b1b43b6380e9d1d3a1d98ee360eb1d980e71ce1ce0759a3ad39983b4e36c7035c0f5a3b3634d982ba7450d64d59b534d31cac68ed61d9c1d6686ac6ae668d66c635b33661acd8d9b1836c761b34d9a0ea746b4d6873581acd99a3666c6cccc36cd86cd368d69b1b36035acd86cda3569acd80d6b46b35730735b20d99b1b1ccd31b1b36366c399b18d9b1b361b186ccd9b0d6b435a6cd86c386b4d68e35b1b1b0d66a6b301cd66a2b9b615b34d664a1e2bc56cd6289accd36366c6cd871b3631b0d9b361c6d8c6c35b31b1b6386e1acd3836a69acc72d60d99ace1acc6cb4d68d67072d1ad38356995ab1aacd0d9b15aab651ce2b5356a10
  decide +kernel

theorem part_lrlrrlllrrrr : start.l.r.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7e8e3a30f43356b2f1e1c78c366b347668d9b1a876366c1d359b0f06ad68d68d7263666cc0ea6d8ad50ea78aec510
  decide +kernel

theorem part_lrlrrlllrrr : start.l.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_lrlrrlllrrrl part_lrlrrlllrrrr

theorem part_lrlrrlllrr : start.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_lrlrrlllrrl part_lrlrrlllrrr

theorem part_lrlrrlllr : start.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.l.l.r (by decide +kernel) part_lrlrrlllrl part_lrlrrlllrr

theorem part_lrlrrlll : start.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.l.l.l (by decide +kernel) part_lrlrrllll part_lrlrrlllr

theorem part_lrlrrllr : start.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7d198ad59ab6b266d2314
  decide +kernel

theorem part_lrlrrll : start.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.l (by decide +kernel) part_lrlrrlll part_lrlrrllr

theorem part_lrlrrlrllll : start.l.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ce68d8dc6c399b18d66b31b31ad4d86b48d599ab30d95aa6cad513636b1a6b4c669b3358b1ab34d586b4ad35524
  decide +kernel

theorem part_lrlrrlrlllrl : start.l.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d93569acd833669b36135a6a5b28d9b1b266b4d4935a6b26b35a1ad359369ad071b36366b426ad4d5a68e596b26ad39690d8d9ac6b4d68586cd8d66b0d9b1acd96836366c6cd86cd8d9b04d9a7346b346cd8d9399a1a6cd8d4d66b082
  decide +kernel

theorem part_lrlrrlrlllrrl : start.l.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8
  decide +kernel

theorem part_lrlrrlrlllrrr : start.l.r.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36364d9b86cd1b370d835a9ad3568359b1b26cd35a366c6c1ad0d9c6c9b26cd364d0dc6c6e26b4d35691ccd8d9a4d9a84d9b1b361ce39c1b636c39c7381b3668d66cd0da7361b4d8366d86d636c06b2d4d65ac8e5972d26b2d641b3635356a36c6c73639c0d9b1b361b4d8d46cd8d6c6d80d96c86e36368e6c6c366d86cda1ce3991b68d9b4371ce0366c5acd359b08d5a9b31b35361ccb96395a8d9b1b361ce3506cb9ac41b4e366c3c78763b07637035b1ad361b3c70ee1c79b0ee00d69ad1b2b5395a86b4d68e7169ce2b650399b4d86cd8d98dc730733670de1ac6cd8d9b01b358da9ab580e71b86cd874f38371d983a6e06cb64d64dc56ca6ad41b3639b0dc6d83673c1ce361ba39c0d69a9aad500
  decide +kernel

theorem part_lrlrrlrlllrr : start.l.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrlrrlrlllrrl part_lrlrrlrlllrrr

theorem part_lrlrrlrlllr : start.l.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrlrrlrlllrl part_lrlrrlrlllrr

theorem part_lrlrrlrlll : start.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrlrrlrllll part_lrlrrlrlllr

theorem part_lrlrrlrllrl : start.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d69ac2dad13968d65a6a3566969ad2d1399b1ccd874e368e9c7381b86b358d9a6cd831ad391ccd8e71b3838d69ad35a139c5c86b4e63969ac39c6c7386cb64d9720db4397235a6b1ccd8e5a6b41b1b239b871d319b4d3598c6b903b0d969a9ad26d51b366c2dc4d6c5c8d69acd616d89ccd2d90d5ce8b3504
  decide +kernel

theorem part_lrlrrlrllrrll : start.l.r.l.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x738e70ad4d69b46ad635b056ca36731696d36369b42d92369b1b4da166ca6b35a35ac359ac6b35a0b39b14738d98b36535b1b46b5a35ac166cdc282
  decide +kernel

theorem part_lrlrrlrllrrlr : start.l.r.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a3673435a6ad1ad35a0e3935b1b46ad68d6b058d66a6b4b4d961b358d69ac1ad8d63671cc6b61b2d8366a6b3581ce39c1c9ab359a359acd0d5a6cb351ad359a0cc36731ad86b35a356b419c9b4d8da6d0b1ce369b0e67383669ccd86b4e66c0dcc369366cd1ad86b4d5a367306720d5a6ad46ccd5a86b4d9ac35a6cd06b989ab598d6cc359ab46ad660d1b32d96366c6c9b3330d56a6cccd9983669b346cd8d93671a86b4d4d669ad340da9b46b58dac135699b3364c6b4cd96986ad4d95aa356a6cccd506c86b3598d9cc366b46cc364dac6d1b63619a35a71acd961ad335a706ad4d9a6b236a6d41ce369c26b4d668d9acd0d69acd46b35683639038
  decide +kernel

theorem part_lrlrrlrllrrl : start.l.r.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lrlrrlrllrrll part_lrlrrlrllrrlr

theorem part_lrlrrlrllrrr : start.l.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x72d2d354d6b1b46b58da169ce39c2c359acd61726d8b0d9a6c9ad358da6c1b46cd35a6b4386b34b35a582d56cad1b2c9b68b394d5a84
  decide +kernel

theorem part_lrlrrlrllrr : start.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrlrrlrllrrl part_lrlrrlrllrrr

theorem part_lrlrrlrllr : start.l.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lrlrrlrllrl part_lrlrrlrllrr

theorem part_lrlrrlrll : start.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrlrrlrlll part_lrlrrlrllr

theorem part_lrlrrlrlrll : start.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce33365b39c39b0dc7039d9436935ae71c61f285b38dc3639a6cd1ad87370d839a7361b361b8e1acd66366371ac6c0d95b29b2b56a0f15ab6510
  decide +kernel

theorem part_lrlrrlrlrlr : start.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x732e7135b8cd1dc3b83c703996b66683a4dc5a6ce36760e6d836c6ce86e073b0ce744e5b3639b0dc61b3b0db360db1b601adacc0f63709ec474f70dc21ccb9c4d9b1b273639b0d9b0371b1a6e370e6c1b36364d99ac6cd80e65b363646e3634d9b1b20e71c9ad9c6c84dc5c9ce371b83673839c6d3686cd81b39c370d9b1b83669b8d1b398738da68d9b01cd8ce786371b87361ce361b636c36c7360e71e3700e6c73706cd8738e6d839b06cd3663669b0d669acd61ce36c6807363a70dc7a0e5b35a366c6c1adb1ad366c0366c761d8dc1b3366c731d34e6800
  decide +kernel

theorem part_lrlrrlrlrl : start.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lrlrrlrlrll part_lrlrrlrlrlr

theorem part_lrlrrlrlrrlllll : start.l.r.l.r.r.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b358e669b839b86d0d9b1b3386ce366370736c3c6d80d66b1ac6cd8d9c1cb4e5a35a6b0d9b1b8d80d99cc6ce86b4d86ce3670d6c6d0e71cc6cce606cd8d66c6b41ce398e71ce0d66cd1b34d9b00d9a6cd876c3b06cd8d86d8e58d87338e6366c6c734d81ce3674369b43969b0d9a6c366c6c6cc6d336680
  decide +kernel

theorem part_lrlrrlrlrrllllr : start.l.r.l.r.r.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3366c35b30d96c9ad36369c0d9b1b31ad8d6c0d99b361b3366c1b336635a6b46b4d81ad368da6c396e1cb700e59ac6b3586cce4f168e5a72d035b26d1acd9686cce4da741cb6635b23969b4cd90d9c6cc6b98da06cd8d5a9ad039c738738e706b4d9b0d9b1cd3606cd366c366c6cd836b1b35a0365b3663636986d9b361c6c8766c36cc3ac741b33666cc6ce61b398d836cd8d9b0db0d66ce1b03b361b661d69b43b4d806ad358d972731b2d39681ab9635728e9c74c365a6d3391b2d36c6721ae4da35b31b40da6cd81b36366c366c6b8d8359b346cd35a6c0d9a734d86cd8e6c6c1d35ad00
  decide +kernel

theorem part_lrlrrlrlrrllll : start.l.r.l.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.l.l.l (by decide +kernel) part_lrlrrlrlrrlllll part_lrlrrlrlrrllllr

theorem part_lrlrrlrlrrlllr : start.l.r.l.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad937235ac364e5b386b646cb4d69c6c873398db1d035a6b360e66c69b4e35ca35a7306d8366727339c1ad366b41b35359b360dd036cb475874e26b1b4e34c6cce4da359a98359b1b1b26cd366686b4d34d68e669ad04
  decide +kernel

theorem part_lrlrrlrlrrlll : start.l.r.l.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lrlrrlrlrrllll part_lrlrrlrlrrlllr

theorem part_lrlrrlrlrrllrll : start.l.r.l.r.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cb4e6d873587386ec39b60dc0e6cc6d8d707386db0e6ce0dc1b34dc399a6e0e6d86c366c6cce1b38d98dc1cdb0e6b00d65ce39c3e0f1c1b3c39ae0dba0f1c35a6b346ccd986cc73639c39b60dc700
  decide +kernel

theorem part_lrlrrlrlrrllrlrl : start.l.r.l.r.r.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d38bb1c4d96c8eb64d6875cc6c1d6c9ad1ce339c635a0738d8e70756a6b43b336635b03b2d935a371c6e361cce603a71b4768e701ce38dc63b46e1d8e0d639c6c738e1d68e70ec7381ccd036d386db1d0763c1b358d6ce0d699ccd60d9a9b366c1acccd9c6c836746ccda1d35b01e68f4e60e730d6cc6b986b4e369a1ad9b0d6ce0d9b19ad8e0738e66c3a746ccd9806b366730d9c6cc73335835a6ccd9c1b33670d996ccc0db1acd686d35b035ad1b34d9b1b381ad99cc366731b4d8d9b01d35b3436c6ce6680d99b31ad1ccd98d87386ccd9c36c366cc6c361b4d8d98e6d8359ac6e06cd8d68ec3666cc6d1b0d99b31b39871b3366c368e0d9b1c6b4d8db06cd8ec35a6c6d800
  decide +kernel

theorem part_lrlrrlrlrrllrlrr : start.l.r.l.r.r.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d3b583ad73340dd86f039ec1f6681e3b0396d386b9c706c6d8d9ad8366b46cd6c0e9b61b636c06ccd9b31b4399b66835a6c6b5a367336036b46cd8e1d8d99d803ad1ce1d6c39c1e66c6b60db336635a06cd8d9c366c738d81d8e70db346d3683b34d99b306d99b31b366035b1ad361b35a399b406ccd98e71c6e30d66b435b1b1b4c73a3639c7072d3667301ccd9b3360e71acd99b3035b61adac0d6d61ad6b41ba3760366c6b46b636386ccd8d68d9b1b186cd8d99c366c6cce06b35a35a6c70d69ad1ad368e0d9ac6cd8e1b358d9b1c00
  decide +kernel

theorem part_lrlrrlrlrrllrlr : start.l.r.l.r.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrlrrlrlrrllrlrl part_lrlrrlrlrrllrlrr

theorem part_lrlrrlrlrrllrl : start.l.r.l.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lrlrrlrlrrllrll part_lrlrrlrlrrllrlr

theorem part_lrlrrlrlrrllrr : start.l.r.l.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738d8ec339c6b4766c1a39666ccd98c366d86e1c9b98d73839c1b35a3671c35a6b439b1366b46b4d686b35cc399a6b41b6366c369ad00eb4d86da70758eb06c9d69b435ad360eccd98d686e66cc6d03666cc733981ad358d36672738cd986cd81ad68d5a6ad9b0369ad60dc4ec6b3666cc1ad635a6ccd981cdb0e6d036666d331ab4d46cd89ccd8d98d69b18d99b1b26b638c366c6cce1ad359803ac74672e276668eccd0ead3568364e67274e1a1ada8f0d359ac6b3351b4d68736235acc6cccd9986d35a86d89ccccd6636356698d9b103997363634736370d359b1b86c84
  decide +kernel

theorem part_lrlrrlrlrrllr : start.l.r.l.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrlrrlrlrrllrl part_lrlrrlrlrrllrr

theorem part_lrlrrlrlrrll : start.l.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrlrrlrlrrlll part_lrlrrlrlrrllr

theorem part_lrlrrlrlrrlrll : start.l.r.l.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1bcc37b03a70f61e61a3699b639b0dc6c3b1b361d8e701b9399adc0dce366e03b1b9c1d9b600e71b1ce368759b0eb63606b3670d738d81cd35a39c6b43ad8766c6b40e6b4d86e71b01ae4e5b236396c9b2d91b06cd8db0db1ad835b1b26b391ad8e4d6c6c8366c6d86d35b06b6364d71b235b1b26b63640379a3b0d636d31b46d8d83b1b3661ccd9c86d9c3b8073ad360eb4d834e75a6c1d69b41b0da674dc4c366e1b386cdb0d86cd8db0d7386b606ad4d5a395ca6b43669ca6ccd46d34d96366728035763b0e760dc7839b61cec1ec3c0736c3b1c3c70e761cd6c1cf03969b1ad361b358d86b4d998d726cc36c6cc7363580771bc1e1e30e786f07d81e31b39c4cd9b1b1b3600
  decide +kernel

theorem part_lrlrrlrlrrlrlr : start.l.r.l.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e67360ee0f13a7ac1d7581ec3c0e999b3636474d93366c6c6e370d80ec7387638763a1ac9d68e70ec7383ad361d69b03666cc733981acd35a72c6c1b38e4db1d1b4e0d9a6c9ad363669b40395a766b0eb434d987334d99b23671c9accd9035738dc391cd8e634d9c6c6c84
  decide +kernel

theorem part_lrlrrlrlrrlrl : start.l.r.l.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrrlrlrrlrll part_lrlrrlrlrrlrlr

theorem part_lrlrrlrlrrlrr : start.l.r.l.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d4e65a79c6cd683cda0dc4f31d6b075ae67301ec3e00df370f50e40ea4f7b07e6681ec3a1f343e703607f364379a0e987ac3d0d072ba0
  decide +kernel

theorem part_lrlrrlrlrrlr : start.l.r.l.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrlrrlrlrrlrl part_lrlrrlrlrrlrr

theorem part_lrlrrlrlrrl : start.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.l (by decide +kernel) part_lrlrrlrlrrll part_lrlrrlrlrrlr

theorem part_lrlrrlrlrrrllll : start.l.r.l.r.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cd8e6d0e6c74d8366e1b8dc0d9a6b3586ccd66c1b34d9b0d99b360366c6b3586b36359ac1cd8e6c39a6cd81acd6366b0d66b1b3580e6d1d3a1d368e9b60738dc781b34d63669ab0d66b1accd58366c6d361b358d69ac06b4d6359ac359ac6b4d60e71b86cd8e9b03599ab31accd661ad35a3599ab40366c6cd61b36366b06e370d9b81acd66c366cd8359b361cce06cd8d66c366c6b360d71b361ccd8369b46cd1b3636981b4d68e9ad0da6b1b4d68371b8738e740d5a6c6ccd4d86b4d8d5a6c1b358d69ac366b1acd60359a6c6ccd61ad36359a6c1b358d9ac366b1b4d606b58d6b0d6b1ad60da6c6cd8d6c00
  decide +kernel

theorem part_lrlrrlrlrrrlllrl : start.l.r.l.r.r.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cce63671b30da6d1ad8d6835a6b3586b4d66c0d6c6d1b4d83671ce1ce39c1ad8da366d1ad80e9c6d4e874cda741ad3668d69b341ce36706cd8d9b1b360d6ce0359b1b38733358d99b06b3635b0d999b61acd681ad366399b1b3360d69ac6ad98d681acd968d66ad0d66b46cd681ce39c39c738369cc6cd86cd366c369cd01ad6368d5ac6b660d6b1b46b58d6cc0d6726cd3661b398d9c6cc0d6a6b51b4da0d9b1b1b36366c1b4e35b1ad00
  decide +kernel

theorem part_lrlrrlrlrrrlllrr : start.l.r.l.r.r.l.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ccd4dc36666cc6e0d669ce1cccd98e7035a6b1ad3661acd635a6ac0d66ad1acd686b58d6b06b6368d9b1b360399c9b33986d3a35b1b41ad3668d69b341b4d8d9b06cd8d9c6ce0d9b4da0399a71b33386cd8d98d99b1c1b336366639d0d99b1d86ce34ec06b6636668d6cc73350d69ace1ad9c35a701b2d366c66c8d5a6ccd43569b3351ab4d99a8366c6cd86cd8d9b01b33663666c6cc35b1ad1b33635b036666b1b33636661acd8d5b1ac0d6b1ad61ad35a8366c738e706b4da366c6b600
  decide +kernel

theorem part_lrlrrlrlrrrlllr : start.l.r.l.r.r.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrlrrlrlrrrlllrl part_lrlrrlrlrrrlllrr

theorem part_lrlrrlrlrrrlll : start.l.r.l.r.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrlrrlrlrrrllll part_lrlrrlrlrrrlllr

theorem part_lrlrrlrlrrrllrl : start.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b99ce1c39c78e1c73639b0d9b1cd60e71b8f00d7319ae62dd1b873639b41cce700da5b8f0dc6e0d706e3c39b1b60d70d9b1b3586cf0d9ac1b8dc3673806b9c78e1c3c71ba3c1b1d368e9ad0d9ac74d98371e1b8dc00
  decide +kernel

theorem part_lrlrrlrlrrrllrrl : start.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x79359d0e9b2d60f1bb078dd03c71b8f40d66b1ce86b38d99d06b358e6d836669b31cdb01b358e9ad0d66b86d36700d9a6d346b366369cc1b5a35b33435ae61ad99b01b34e6b0d66c6b4d606b4d668d69acd435b1ad606db0f439b661ba0f1e1b8f03669b331ad366c686cd366635a6cd8d06cd6367334366b1b3668036b661ec874dd0dae07339c1b2d636669d0e5b4e1ccd3a0d99a6ccd1cdb06ccd63666c7603a6b46f21d3968e9ad01b334d99a39b660da5cb1b8cd8db303719b1b33474d6b4d81b63366371c6c39ad9b00e9b386d686b4d670f26b380d99a6cc6e38d8d99a1b4d3698d69b31b6341b34d9ac359a6b3581d8d9a8e9b66c0db1b3474db3603a6d1cdb307368e6d9800
  decide +kernel

theorem part_lrlrrlrlrrrllrrr : start.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6f23d0e9cb46d6cc0d730d69ace1ad98d99ac1ace359c396a6b381cda37439ac73680d671acf3072d4e59d81cb358e6d9b03969ccc736cc0735a36b43a6b874da0733358e6e60d99a6cc736c0d66b1d35b3606ccd3663a6d980da6b86b4d6706b34dc3671ace00e71bc8e1c79365ac3a6b69c0d6cc6b4e1d98d99ac0f471ba3d01ad98e5a743b26ccd60d96b1b334eb072da63969d80dd1e86d68de40d99b1b331cec1cb4e8d99a7606ccd8d998e6d983666cc6ce34736cc06b66359c3cc6ccd43969ace1ad359c00
  decide +kernel

theorem part_lrlrrlrlrrrllrr : start.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrlrrlrlrrrllrrl part_lrlrrlrlrrrllrrr

theorem part_lrlrrlrlrrrllr : start.l.r.l.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lrlrrlrlrrrllrl part_lrlrrlrlrrrllrr

theorem part_lrlrrlrlrrrll : start.l.r.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrlrrlrlrrrlll part_lrlrrlrlrrrllr

theorem part_lrlrrlrlrrrlrll : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74b9c738738e6c1b36366c0f1c6e3706d1b36369ac366b1b35839c7361b8e6c039d86bb074ecc39d981d3a371e60733c70e35b1ad1ad98d9b306d8d9a35b31b341d368e9d0e6d1d8db0035a5cd8e6c399cd8366e1b3606e370e71ce0e71b60d6c6cd61ae359b06ce70d9b01b9b473b073636d81b8f0dc780dc78738f41ae61ad358d69b34359ac6cd359839b1d36c1b36369b400
  decide +kernel

theorem part_lrlrrlrlrrrlrlrl : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cdc39e43c76873c0f1e1e3c0d69b1ad8d706b4d8d69ce06cd6371ac39ac78d6035c6ae1ae366706b3639b0d66b1ce06cd63a6b4366b1b36606b3568e5a7334366b46b5a0d9b1b361b36366c0374786f0f41ae46e35c371ae0d69cdc1b8d6d80e9b31d3586e370f1b806b363999c35cd8d86ccce0db46b3a1ae8d67603a6b474d6cc1e635a3a6b40d999b26c6cd336663706b35363666ccc7381accd58d999b330d5a6c6b3663600
  decide +kernel

theorem part_lrlrrlrlrrrlrlrr : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6e8f60e6e61bb0399e383999ab1acd9986b8d635c6ac1b4d63b1ad0d9ac6d8d680d69acc6b663666a1ccd359c399a6b381cda39d0e9b1d3681ab4d8d999b26c35a6c6ccd4d8359ac6cd3561ad36359ac0399e8e1c6e71b0d9b1a8eb361b3636660dc6b1b668d66c6c0ecc6cd9a1d635b360758d9a3a6b66c01d98d99a8ecc72db1b0396ce1b3358766c3666cc0dd86e874ec37980d99a71b3331b363638d9c6c706cccd98d8d9b1b1b3631b81b3353598d99b26cd8d90d666ccc6ccd4e66600
  decide +kernel

theorem part_lrlrrlrlrrrlrlr : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lrlrrlrlrrrlrlrl part_lrlrrlrlrrrlrlrr

theorem part_lrlrrlrlrrrlrl : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lrlrrlrlrrrlrll part_lrlrrlrlrrrlrlr

theorem part_lrlrrlrlrrrlrr : start.l.r.l.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e5ba3d0e9ae46e835cc0f33e470c3a6b4ba6b4735b3078f0e6b81e38dc7807ecc3e43787b20d72037a48
  decide +kernel

theorem part_lrlrrlrlrrrlr : start.l.r.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrlrrlrlrrrlrl part_lrlrrlrlrrrlrr

theorem part_lrlrrlrlrrrl : start.l.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrlrrlrlrrrll part_lrlrrlrlrrrlr

theorem part_lrlrrlrlrrrrll : start.l.r.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d68e9d0d663968d99cc72d60d69a6cc66ccd630d69b1ab4dc1ad3635a6e06cd8d66b0d9b1ad3606d368da6c3671ad8da06b4e5a399d30d66b46b35a0d9cc366c6cd8d86e603969cc69cce6369d0e5a6b41b366c1b3393671b3835a6cd681ad34e99d31ad35836c35a6cd986e0366c6c6c9b370dc6c371b06cd8d9359ac6ccd81ad8d8d9359b1b361b339835a6d1b36366c06cd8d8e4d9b1b235b1b86c9ad3680
  decide +kernel

theorem part_lrlrrlrlrrrrlrl : start.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4dc719e370e0db1b19e36d8386cd8dc39369b1b6361b8dc0365b8d8c6d8d8cd9b1b8720
  decide +kernel

theorem part_lrlrrlrlrrrrlrrl : start.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b98e6d835b8371359b1b33b06b9b581b6c39b035a6b1a74d6d0e70d91b336639b60d99cc6d35ad035b1ae1ad3700ec6c7638758e86a6d8e70db46e0d6b4d86b5a6c0e669b3906b334d69cb46b06d8d9ab439b43c4d9ad61b366b41ba37035a6c6cb1acd473626cd8d998d66c6ccc36c7331b3600
  decide +kernel

theorem part_lrlrrlrlrrrrlrrr : start.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1acdc366b8399a6e8371b0d66e86b4dd072d39b606cd8dc0d69ad1b33661ac6d359a39ad6c6c0db1acd99b3039b61b81acd68e5a358d9b1b361b63670735b0dc03a6d1cd686b35c3a6ce0738dc781ae35c3969b3835a6e86b34dc0e6b1cd86cd8e6c06b3639b670359ac736cc0d669d35b34d81acd639ad9b00d9ae1d35c1b370d66b80d69acd1cb9399c86b58d6b06d3668e9ad983c734736b6039b1cda1cd8e6d800
  decide +kernel

theorem part_lrlrrlrlrrrrlrr : start.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrlrrlrlrrrrlrrl part_lrlrrlrlrrrrlrrr

theorem part_lrlrrlrlrrrrlr : start.l.r.l.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_lrlrrlrlrrrrlrl part_lrlrrlrlrrrrlrr

theorem part_lrlrrlrlrrrrl : start.l.r.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrlrrlrlrrrrll part_lrlrrlrlrrrrlr

theorem part_lrlrrlrlrrrrr : start.l.r.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7c71ec18f1c6ec19b3639ac36c6b8371c0eb49cce6339b1ba1d358e9ad0738dc700f4cb647b0f0ce9d18d9b1ae1b706c9d8d70f386db0371b803cb47c8366c6cd86cd8d706e361ad8d66c3969b0d9b1b06b6366c35a6e0d9b1b0da69b1b4cd981cd8e6d0da6b1cd60d9e1b8f0359ac6b3586b4d8d69b06cd8d9b0e6c6cd60359ac6b4d61ad36359ae073639b0d9b1b3606cd8d69b0d9b1acd8366c6b361ad8d9b006b70e5b60ee0d93cc6e61e63b60738dc0d9726c6d87326cb64d8e5b26c3b1ac74d80d99a7386b361b89b33939c3666cc6e36c0db1ac6b3606b34d66a359cb1ad1b36366c01b2e4d9b1c9cd8e6c3666c0dc6c69b8dc39c1b38d8d9371b1ad8738d80e65b36391b8d8d366c6c80
  decide +kernel

theorem part_lrlrrlrlrrrr : start.l.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrlrrlrlrrrrl part_lrlrrlrlrrrrr

theorem part_lrlrrlrlrrr : start.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_lrlrrlrlrrrl part_lrlrrlrlrrrr

theorem part_lrlrrlrlrr : start.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lrlrrlrlrrl part_lrlrrlrlrrr

theorem part_lrlrrlrlr : start.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrlrrlrlrl part_lrlrrlrlrr

theorem part_lrlrrlrl : start.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrrlrll part_lrlrrlrlr

theorem part_lrlrrlrrlll : start.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x765a3335a66b48db3361b370e398d969d073561d94d6a26b3350
  decide +kernel
