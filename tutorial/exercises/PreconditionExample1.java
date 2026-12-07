// openjml -esc PreconditionExample1.java
public class PreconditionExample1 {
	
	//@ requires !Double.isNaN(balance) && Double.isFinite(balance);
	//@ requires 0.0 < balance;
	//@ requires !Double.isNaN(price) && Double.isFinite(price);
	//@ requires 0 <= price;
        //@ requires 0 < n;
	//@ requires price * n <= balance;
	//@ ensures Math.abs(\result - \old(balance-(price*n))) < 0.001;
	//@ ensures 0.0 <= \result;
	public double balanceUpdate(double balance, double price, int n) {
		balance = balance - (price*n);
                //@ assume Math.abs(balance - \old(balance-(price*n))) < 0.001;
		return balance;
	}

}
